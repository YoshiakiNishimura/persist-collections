import unittest
from size_reads import MIB, positive, screen


def row(trial=1, **fields):
    r = dict(plan="test", cap_bytes=64*MIB, round=trial, count=100,
             read_ns=10_000_000, p99_ns=250_000, io_bytes=409600,
             max_events=0, oom_kill=0, resident_before=0, second_seed=trial)
    r["pass"] = 2
    return dict(r, **fields)


class Sizing(unittest.TestCase):
    def test_same_run_thresholds_and_units(self):
        rows = [row(), row(2, p99_ns=251000, max_events=19), row(3, read_ns=11000000)]
        self.assertEqual(list(screen(rows, 10000, 250)),
                         [("test", 64, 1, 3, 1, 10000, 250, 251, 39.0625, 39.0625, 39.0625)])

    def test_reject_bad_samples(self):
        for rows in ([], [row(), row()], [row(oom_kill=1)], [row(batch_size="32")],
                     [row(), row(plan="other", second_seed=7)],
                     [row(), row(2), row(plan="other")], [row(resident_before=1)]):
            with self.assertRaises(ValueError):
                list(screen(rows, 1, 1))

    def test_invalid_target(self):
        for x in ("0", "-1", "nan", "inf"):
            with self.assertRaises(ValueError):
                positive(x)

    def test_locality_arms_are_separate_and_paired(self):
        first = row(layout="clustered", trace_sha256="a")
        second = row(layout="scattered", trace_sha256="b")
        estimates = list(screen([first, second], 10000, 250))
        self.assertEqual([s[0] for s in estimates], ["test/clustered", "test/scattered"])
        with self.assertRaises(ValueError):
            list(screen([first, dict(first, plan="other", trace_sha256="x")], 10000, 250))
