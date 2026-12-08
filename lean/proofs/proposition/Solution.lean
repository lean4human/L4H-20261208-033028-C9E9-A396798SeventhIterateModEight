-- trureturing-ref: 2c59c13aa5f9f7bccf16b802de9a1d3fc22cc71f
import Target
import D5.S1.Recurrence.Residue.IterateProductFourFiveSeventhModEight

open PowerSeries
open D5.S1.Recurrence.Invariants.CompositionalIterateCongruence (iterate)
open D5.S1.Recurrence.Residue.IterateProductFourFiveEighthModEight (generatingSeries)
open private coeff_eq_of_dvd iterate_constant product_contract from
  D5.S1.Recurrence.Invariants.ThreeFourIterateProductModSix

private theorem a396798_iterates_eq (A : PowerSeries ℤ) (k : ℕ) :
    a396798Iterate A k = iterate A k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [a396798Iterate, iterate, ih]

/- The stabilization argument is adapted from IterateProductFourFiveEighthModEight.lean
   in the pinned TrureTuring revision, under the Apache License 2.0. -/
private theorem a396798_source_spec :
    constantCoeff generatingSeries = 0 ∧
      generatingSeries = X + iterate generatingSeries 4 * iterate generatingSeries 5 := by
  let step : PowerSeries ℤ → PowerSeries ℤ := fun f => X + iterate f 4 * iterate f 5
  let approx (d : ℕ) : PowerSeries ℤ := step^[d] 0
  have approx_succ (d : ℕ) : approx (d + 1) = step (approx d) :=
    Function.iterate_succ_apply' step d 0
  have approx_zero (d : ℕ) : constantCoeff (approx d) = 0 := by
    induction d with
    | zero => simp [approx]
    | succ d ih =>
      rw [approx_succ]
      simp only [step, map_add, constantCoeff_X, map_mul,
        iterate_constant _ ih, mul_zero, zero_add]
  have stable {d e : ℕ} (h : d ≤ e) :
      (X : PowerSeries ℤ) ^ d ∣ approx d - approx e := by
    induction d generalizing e with
    | zero => simp
    | succ d ih =>
      cases e with
      | zero => omega
      | succ e =>
        rw [approx_succ, approx_succ]
        exact product_contract (approx_zero d) (approx_zero e) (ih (by omega)) 4 5
  have source_approx (d : ℕ) : (X : PowerSeries ℤ) ^ d ∣ generatingSeries - approx d := by
    apply X_pow_dvd_iff.mpr
    intro n hn
    simp only [map_sub, sub_eq_zero, generatingSeries, coeff_mk]
    exact coeff_eq_of_dvd (stable (by omega : n + 1 ≤ d)) (Nat.lt_succ_self n)
  have source_zero : constantCoeff generatingSeries = 0 := by
    rw [← coeff_zero_eq_constantCoeff,
      coeff_eq_of_dvd (source_approx 1) (by decide : 0 < 1), coeff_zero_eq_constantCoeff]
    exact approx_zero 1
  refine ⟨source_zero, ?_⟩
  ext n
  have h := coeff_eq_of_dvd (source_approx (n + 2)) (by omega : n < n + 2)
  rw [approx_succ] at h
  exact h.trans (coeff_eq_of_dvd
    (product_contract source_zero (approx_zero (n + 1)) (source_approx (n + 1)) 4 5)
    (by omega : n < n + 1 + 1)).symm

theorem wishpool_solution : wishpool_target_prop := by
  intro A hzero heq n hn
  simp only [a396798_iterates_eq] at heq ⊢
  obtain ⟨source_zero, source_eq⟩ := a396798_source_spec
  have agree (d : ℕ) : (X : PowerSeries ℤ) ^ d ∣ A - generatingSeries := by
    induction d with
    | zero => simp
    | succ d ih =>
      simpa only [← heq, ← source_eq] using product_contract hzero source_zero ih 4 5
  have source_eq_A : A = generatingSeries := by
    ext m
    exact coeff_eq_of_dvd (agree (m + 1)) (Nat.lt_succ_self m)
  rw [source_eq_A]
  exact D5.S1.Recurrence.Residue.IterateProductFourFiveSeventhModEight.result n hn
