import Mathlib.RingTheory.PowerSeries.Substitution

open PowerSeries

/-- Compositional iteration with the identity series at step zero. -/
noncomputable def a396798Iterate (A : PowerSeries ℤ) : ℕ → PowerSeries ℤ
  | 0 => X
  | k + 1 => (a396798Iterate A k).subst A

/-- Hanna's seventh-iterate conjecture in OEIS A396798. -/
def wishpool_target_prop : Prop :=
  ∀ (A : PowerSeries ℤ), constantCoeff A = 0 →
    A = X + a396798Iterate A 4 * a396798Iterate A 5 →
    ∀ n : ℕ, 1 < n →
      (8 : ℤ) ∣ coeff n (a396798Iterate A 7) -
        (if (n - 2) % 4 = 0 then 7
         else if (n - 2) % 4 = 1 then 1
         else if (n - 2) % 4 = 2 then 3 else 5)
