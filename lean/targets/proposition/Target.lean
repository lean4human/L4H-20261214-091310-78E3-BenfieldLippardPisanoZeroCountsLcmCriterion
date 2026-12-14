import Mathlib

/-- The integer sequence from Question 4.32. -/
def benfieldLippard432Fib (K : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | i + 2 => K * benfieldLippard432Fib K (i + 1) + benfieldLippard432Fib K i

/-- The first positive return time of the modular state with consecutive entries. -/
noncomputable def benfieldLippard432Period (K : ℤ) (d : ℕ) : ℕ :=
  Function.minimalPeriod
    (fun state : ZMod d × ZMod d => (state.2, (K : ZMod d) * state.2 + state.1)) (0, 1)

/-- The first positive zero index. A positive modulus always has such an index. -/
noncomputable def benfieldLippard432Rank (K : ℤ) (d : ℕ) : ℕ := by
  classical
  exact if h : ∃ i : ℕ, 0 < i ∧ (benfieldLippard432Fib K i : ZMod d) = 0 then
    Nat.find h
  else 0

/-- The number of zero residues in one period, with the initial zero included. -/
noncomputable def benfieldLippard432Order (K : ℤ) (d : ℕ) : ℕ :=
  ((Finset.range (benfieldLippard432Period K d)).filter
    (fun i => (benfieldLippard432Fib K i : ZMod d) = 0)).card

/-- The exact valuation criterion for the order-one case in Question 4.32. -/
def wishpool_target_prop : Prop :=
  ∀ (K : ℤ) (m n : ℕ), 0 < m → 0 < n → Even K → (Even m ∨ Even n) →
    benfieldLippard432Order K m = 1 →
    (benfieldLippard432Order K n = 2 ∨ benfieldLippard432Order K n = 4) →
    (benfieldLippard432Order K (Nat.lcm m n) = 1 ↔
      padicValNat 2 (benfieldLippard432Rank K n) + padicValNat 2 (benfieldLippard432Order K n)
        ≤ padicValNat 2 (benfieldLippard432Rank K m))
