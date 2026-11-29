use std::marker::PhantomData;

/// One closed, constrained family of changes over a set of valid states.
///
/// `validate` defines membership in the state set. `apply` defines the only
/// admitted changes. A successful transition is checked again by
/// [`ValidState::apply`] before it can become another [`ValidState`].
pub(crate) trait RestrictedApply<S> {
    /// The complete change language admitted by this operation family.
    type Change;
    /// A rejected initial state or transition.
    type Error;

    /// Check that a value belongs to the valid state set.
    fn validate(state: &S) -> Result<(), Self::Error>;

    /// Propose the result of one admitted change.
    ///
    /// This function checks change-specific preconditions. The returned
    /// candidate is not trusted: [`ValidState::apply`] checks set membership
    /// before publishing it.
    fn apply(state: &S, change: Self::Change) -> Result<S, Self::Error>;
}

/// An element proven by runtime validation to belong to `A`'s state set.
///
/// The value is private. There is no mutable accessor, so callers cannot turn
/// a valid state into an invalid one. Construction and every state transition
/// pass through the same operation family.
///
pub(crate) struct ValidState<S, A> {
    value: S,
    operation: PhantomData<fn() -> A>,
}

impl<S: Clone, A> Clone for ValidState<S, A> {
    fn clone(&self) -> Self {
        Self {
            value: self.value.clone(),
            operation: PhantomData,
        }
    }
}

impl<S, A: RestrictedApply<S>> ValidState<S, A> {
    /// Admit an externally obtained value only after checking set membership.
    pub(crate) fn try_new(value: S) -> Result<Self, A::Error> {
        A::validate(&value)?;
        Ok(Self {
            value,
            operation: PhantomData,
        })
    }

    /// Apply one admitted change and publish it only if the result is valid.
    ///
    /// Failure leaves `self` unchanged. This is the Rust form of the partial
    /// operation `apply : D x Delta -> D` whose codomain is the same valid set.
    #[must_use = "a successful apply returns a new valid state"]
    pub(crate) fn apply(&self, change: A::Change) -> Result<Self, A::Error> {
        let candidate = A::apply(&self.value, change)?;
        A::validate(&candidate)?;
        Ok(Self {
            value: candidate,
            operation: PhantomData,
        })
    }

    /// Borrow the state for read-only restriction and observation.
    pub(crate) const fn get(&self) -> &S {
        &self.value
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Clone, Debug, Eq, PartialEq)]
    struct Account {
        balance: u64,
        closed: bool,
    }

    enum AccountChange {
        Deposit(u64),
        Withdraw(u64),
        Close,
    }

    #[derive(Debug, Eq, PartialEq)]
    enum AccountError {
        BalanceLimit,
        Closed,
        InsufficientFunds,
        NonzeroBalance,
    }

    struct AccountOperations;

    impl RestrictedApply<Account> for AccountOperations {
        type Change = AccountChange;
        type Error = AccountError;

        fn validate(state: &Account) -> Result<(), Self::Error> {
            if state.balance > 100 {
                Err(AccountError::BalanceLimit)
            } else {
                Ok(())
            }
        }

        fn apply(state: &Account, change: Self::Change) -> Result<Account, Self::Error> {
            if state.closed {
                return Err(AccountError::Closed);
            }
            match change {
                AccountChange::Deposit(amount) => Ok(Account {
                    balance: state
                        .balance
                        .checked_add(amount)
                        .ok_or(AccountError::BalanceLimit)?,
                    closed: false,
                }),
                AccountChange::Withdraw(amount) => Ok(Account {
                    balance: state
                        .balance
                        .checked_sub(amount)
                        .ok_or(AccountError::InsufficientFunds)?,
                    closed: false,
                }),
                AccountChange::Close if state.balance == 0 => Ok(Account {
                    balance: 0,
                    closed: true,
                }),
                AccountChange::Close => Err(AccountError::NonzeroBalance),
            }
        }
    }

    #[test]
    fn initial_values_must_belong_to_the_valid_set() {
        let result = ValidState::<_, AccountOperations>::try_new(Account {
            balance: 101,
            closed: false,
        });
        assert_eq!(result.err(), Some(AccountError::BalanceLimit));
    }

    #[test]
    fn postcondition_is_checked_even_when_the_transition_returns_a_candidate() {
        let state = ValidState::<_, AccountOperations>::try_new(Account {
            balance: 90,
            closed: false,
        })
        .expect("valid initial state");
        let result = state.apply(AccountChange::Deposit(11));
        assert_eq!(result.err(), Some(AccountError::BalanceLimit));
        assert_eq!(state.get().balance, 90);
    }

    #[test]
    fn change_preconditions_are_part_of_the_restricted_operation() {
        let state = ValidState::<_, AccountOperations>::try_new(Account {
            balance: 10,
            closed: false,
        })
        .expect("valid initial state");
        assert_eq!(
            state.apply(AccountChange::Withdraw(11)).err(),
            Some(AccountError::InsufficientFunds)
        );
        assert_eq!(
            state.apply(AccountChange::Close).err(),
            Some(AccountError::NonzeroBalance)
        );
    }

    #[test]
    fn successful_changes_remain_inside_the_same_state_set() {
        let initial = ValidState::<_, AccountOperations>::try_new(Account {
            balance: 10,
            closed: false,
        })
        .expect("valid initial state");
        let empty = initial
            .apply(AccountChange::Withdraw(10))
            .expect("admitted withdrawal");
        let closed = empty.apply(AccountChange::Close).expect("admitted close");
        assert_eq!(
            closed.get(),
            &Account {
                balance: 0,
                closed: true
            }
        );
        assert_eq!(
            closed.apply(AccountChange::Deposit(1)).err(),
            Some(AccountError::Closed)
        );
    }
}
