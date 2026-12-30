// Linux only. Run inside an isolated group against a closed private database.
#include <algorithm>
#include <chrono>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>
#include <fcntl.h>
#include <vector>
namespace fs = std::filesystem;
using Clock = std::chrono::steady_clock;
using Bytes = std::uintmax_t;
using namespace std::chrono;

int main(int argc, char **argv) {
    if (argc < 5) return 2;
    auto start = Clock::now();
    const std::string mode(argv[2]);
    const bool rotate = mode == "rotate" || mode == "prefix";
    if (!rotate && mode != "forward" && mode != "cold") return 2;
    const size_t page = sysconf(_SC_PAGESIZE);
    const size_t width = 32 * page;
    std::vector<char> buf(width);
    std::vector<fs::path> files;
    Bytes total = 0;
    for (auto &item : fs::recursive_directory_iterator(argv[1])) {
        if (!item.is_regular_file()) continue;
        if (auto size = item.file_size()) {
            total += size;
            files.push_back(item.path());
        }
    }
    std::sort(files.begin(), files.end());
    const Bytes pivot = rotate ? (total/10/width)*width : 0;
    Bytes touched = 0;
    // Concatenate all regular files logically, so multi-SST engines get
    // the same fraction moved to the end as single-file engines.
    auto read_segment = [&](Bytes begin, Bytes end) {
        Bytes base = 0;
        for (auto &path : files) {
            Bytes next = base + fs::file_size(path);
            Bytes lo = std::max(base,begin), hi = std::min(next,end);
            if (lo < hi) {
                std::ifstream in(path, std::ios::binary);
                in.exceptions(std::ios::failbit | std::ios::badbit);
                in.seekg(lo-base);
                while (lo < hi) {
                    auto n = std::min<Bytes>(width,hi-lo);
                    in.read(buf.data(),n);
                    touched += n;
                    lo += n;
                }
            }
            base = next;
        }
    };
    if (mode != "cold" && mode != "prefix") read_segment(pivot,total);
    read_segment(0,pivot);
    if (touched != (mode == "cold" ? 0 : mode == "prefix" ? pivot : total)) return 3;
    auto warm = Clock::now();
    size_t missing = 0, low_missing = 0, pages = 0;
    Bytes offset = 0;
    for (auto &path : files) {
        size_t n = fs::file_size(path);
        int fd = open(path.c_str(),O_RDONLY);
        if (fd < 0) return 4;
        auto addr = mmap(nullptr,n,PROT_NONE,MAP_PRIVATE,fd,0);
        close(fd);
        std::vector<unsigned char> bits((n+page-1)/page);
        if (addr == MAP_FAILED || mincore(addr,n,bits.data())) return 5;
        if (munmap(addr,n)) return 6;
        for (size_t i=0; i<bits.size(); ++i) {
            if (!(bits[i]&1)) {
                ++missing;
                if (offset + i*page < total/10) ++low_missing;
            }
        }
        offset += n;
        pages += bits.size();
    }
    auto ready = Clock::now();
    pid_t pid = fork();
    if (pid == 0) {
        execvp(argv[3],argv+3);
        _exit(127);
    }
    int status;
    if (pid < 0 || waitpid(pid,&status,0)!=pid || !WIFEXITED(status) || WEXITSTATUS(status)) return 7;
    auto end = Clock::now();
    std::cout << touched << ',' << pivot << ',' << pages << ',' << missing << ',' << low_missing
              << ',' << duration_cast<nanoseconds>(warm-start).count()
              << ',' << duration_cast<nanoseconds>(ready-warm).count()
              << ',' << duration_cast<nanoseconds>(end-start).count() << '\n';
}
