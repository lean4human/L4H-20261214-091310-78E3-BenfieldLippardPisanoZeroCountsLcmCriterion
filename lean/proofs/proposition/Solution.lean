-- trureturing-ref: 6b6efb576108c224a5ba9cb8b28c2acd83eb8742
import Target
import D5.S1.Recurrence.Pisano.BenfieldLippardQuestion432

open D5.S1.Recurrence.Pisano.BenfieldLippardQuestion432 (kFib kPeriod order rank question432_exact)
open D5.S1.Recurrence.LucasEvenDescent
  (lucasU lucas_recurrence entry_point_spec lucas_eq_zero_iff_entry_dvd)

private theorem benfieldLippard432_fib_eq (K : ℤ) :
    ∀ i : ℕ, benfieldLippard432Fib K i = kFib K i := by
  refine Nat.twoStepInduction rfl rfl ?_
  intro i hi hiNext
  rw [benfieldLippard432Fib, kFib, hi, hiNext]

private theorem benfieldLippard432_cast_fib (K : ℤ) (d : ℕ) :
    ∀ i : ℕ, (benfieldLippard432Fib K i : ZMod d) =
      lucasU (K : ZMod d) (-1 : (ZMod d)ˣ) (i : ℤ) := by
  obtain ⟨hzero, hone, hstep⟩ := lucas_recurrence (K : ZMod d) (-1 : (ZMod d)ˣ)
  refine Nat.twoStepInduction ?_ ?_ ?_
  · simpa [benfieldLippard432Fib] using hzero.symm
  · simpa [benfieldLippard432Fib] using hone.symm
  · intro i hi hiNext
    rw [benfieldLippard432Fib, Int.cast_add, Int.cast_mul, hi, hiNext]
    simpa [Int.natCast_add] using (hstep (i : ℤ)).symm

private theorem benfieldLippard432_rank_eq (K : ℤ) (d : ℕ) (hd : 0 < d) :
    benfieldLippard432Rank K d = rank K d := by
  classical
  haveI : NeZero d := ⟨Nat.ne_of_gt hd⟩
  have rankPositive : 0 < rank K d :=
    (entry_point_spec (K : ZMod d) (-1 : (ZMod d)ˣ)).1
  have zeroIff (i : ℕ) : (benfieldLippard432Fib K i : ZMod d) = 0 ↔ rank K d ∣ i := by
    unfold rank
    rw [benfieldLippard432_cast_fib, lucas_eq_zero_iff_entry_dvd, Int.natCast_dvd_natCast]
  have rankZero : (benfieldLippard432Fib K (rank K d) : ZMod d) = 0 :=
    (zeroIff _).mpr (dvd_refl _)
  have existsZero : ∃ i : ℕ, 0 < i ∧ (benfieldLippard432Fib K i : ZMod d) = 0 :=
    ⟨rank K d, rankPositive, rankZero⟩
  unfold benfieldLippard432Rank
  rw [dif_pos existsZero]
  apply Nat.le_antisymm
  · exact Nat.find_min' existsZero ⟨rankPositive, rankZero⟩
  · have liesAtZero := Nat.find_spec existsZero
    exact Nat.le_of_dvd liesAtZero.1 ((zeroIff _).mp liesAtZero.2)

private theorem benfieldLippard432_order_eq (K : ℤ) (d : ℕ) :
    benfieldLippard432Order K d = order K d := by
  have periodEq : benfieldLippard432Period K d = kPeriod K d := rfl
  simp only [benfieldLippard432Order, order, periodEq, benfieldLippard432_fib_eq]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro K m n hm hn hK hmn hmOrder hnOrder
  simp only [benfieldLippard432_order_eq, benfieldLippard432_rank_eq K m hm,
    benfieldLippard432_rank_eq K n hn] at hmOrder hnOrder ⊢
  exact question432_exact K hm hn hK hmn hmOrder hnOrder
