import Projections.DilateHadCost

/-! # The independent sum estimate on a controlled pair -/

namespace Projections.Dilate

variable {G : Type} [AddCommGroup G]

/-- The two first-order terms cost 9k and 80k. -/
theorem IndControl.bound89 {P Q : Dist G} {C : ℝ} {k : ℕ}
    (h : IndControl P Q C (2^(6*k))) (hk : 10 ≤ k)
    {l : ℕ} (hl : l*k ≤ 2^k + k) (hc : (2:ℝ)^k ≤ C) {a b : ℤ}
    (ha : a.natAbs < 2^(k*l)) (hb : b.natAbs < 2^(k*l)) :
    ((P.sc a).cv (Q.sc b)).H ≤ M P Q + (2*(k:ℝ)*l + 89*k)*d P Q := by
  linarith only [Had.cost P Q k l ha hb,Had.sum_bound h hk hc hl,Had.initial h hk hc]

theorem IndControl.bound {P Q : Dist G} {C : ℝ} {k : ℕ}
    (h : IndControl P Q C (2^(6*k))) (hk : 10 ≤ k)
    {l : ℕ} (hl : l*k ≤ 2^k + k) (hc : (2:ℝ)^k ≤ C) {a b : ℤ}
    (ha : a.natAbs < 2^(k*l)) (hb : b.natAbs < 2^(k*l)) :
    ((P.sc a).cv (Q.sc b)).H ≤ M P Q + (2*(k:ℝ)*l + 5000*k)*d P Q := by
  refine (h.bound89 hk hl hc ha hb).trans ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (by linarith only [Nat.cast_nonneg (α:=ℝ) k]) (d_nonneg P Q)) _

end Projections.Dilate
