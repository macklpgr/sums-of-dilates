import Projections.DilateLog
import Projections.DilateIndLower

namespace Projections.Dilate

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

/-! # Primitive lower bounds with no Gaussian approximation -/

theorem force_bits {a b : ℤ} {H n m : ℕ} {C : ℝ}
    (hc : Nat.Coprime a.natAbs b.natAbs) (hH : max a.natAbs b.natAbs = H)
    (hp : 2^(2*n+m) ≤ H) (hC : 0 ≤ C)
    (h : ∀ P : Dist ℤ, ((P.sc a).cv (P.sc b)).H ≤ P.H + C*d P P) :
    2*(n:ℝ)*m ≤ C*((n:ℝ)+3) := by
  rw [pow_add] at hp
  have e := independent_forces_three hc hH (by positivity) hp hC h
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,← mul_assoc] at e
  exact le_of_mul_le_mul_right e (log_pos (by norm_num))

theorem root_defect {x n m C : ℝ} (hl : 16 ≤ x)
    (hn : n ≤ √x) (hn' : √x < n+1)
    (hm : x < 2*n+m+1) (h : 2*n*m ≤ C*(n+3)) :
    2*x - 10*√x - 2 ≤ C := by
  have hp : 0 ≤ n := by nlinarith [sqrt_nonneg x,sq_sqrt (show 0 ≤ x by linarith)]
  have hu : x ≤ √x * (n+3) := by
    nlinarith only [sq_sqrt (show 0 ≤ x by linarith),sqrt_nonneg x,
      mul_le_mul_of_nonneg_left hn'.le (sqrt_nonneg x)]
  apply le_of_mul_le_mul_right _ (show 0 < n+3 by linarith)
  nlinarith only [h,hu,mul_le_mul_of_nonneg_left hm.le hp,
    mul_le_mul_of_nonneg_left hn hp,sqrt_nonneg x]

/-- For every primitive pair at height H, the iid restriction over the
integers alone forces the leading constant two. -/
theorem independent_lower {a b : ℤ} {H : ℕ} {C : ℝ} (hh : 2^16 ≤ H)
    (hc : Nat.Coprime a.natAbs b.natAbs) (hH : max a.natAbs b.natAbs = H)
    (hC : 0 ≤ C) (h : ∀ P : Dist ℤ, ((P.sc a).cv (P.sc b)).H ≤ P.H + C*d P P) :
    2*bin H - 10*√(bin H) - 2 ≤ C := by
  let x := bin H
  have hl : 16 ≤ x := by exact_mod_cast bin_lb hh
  let n := ⌊√x⌋₊
  let m := ⌊x-2*n⌋₊
  have hn : (n:ℝ) ≤ √x := Nat.floor_le (sqrt_nonneg x)
  have hn' : √x < n+1 := Nat.lt_floor_add_one _
  have he : 0 ≤ x-2*n := by
    have hs : 4 ≤ √x := by nlinarith [sqrt_nonneg x,sq_sqrt (show 0 ≤ x by linarith)]
    nlinarith [sq_sqrt (show 0 ≤ x by linarith)]
  have hu : (m:ℝ) ≤ x-2*n := Nat.floor_le he
  have hv : x-2*n < m+1 := Nat.lt_floor_add_one _
  have hp : (2:ℝ)^(2*n+m) ≤ H := by
    have hhp : 0 < H := by omega
    refine of_bin_le (by positivity) (by positivity) ?_
    rw [bin_pow]
    push_cast
    change 2*(n:ℝ)+m ≤ x
    linarith
  exact root_defect hl hn hn' (by linarith) (force_bits (n:=n) (m:=m) hc hH (by exact_mod_cast hp) hC h)

end
end Projections.Dilate

