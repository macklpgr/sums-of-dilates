import Projections.DilateManyScale

namespace Projections.Dilate.Many

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

open Projections.Dilate.Dist


variable {k r : ℕ} {Q : Dist G} {l : Terms G} {ε : ℝ}

theorem Near.growth (h : Near k r ε Q l) (hc : 40 ≤ opt k r)
    (he : 0 ≤ ε) (j : ℕ) (ht : 4*(2:ℝ)^j*ε ≤ 1) :
    (opt k r+3)*cost Q l + level k Q (2^j) ≤
      (opt k r+36)*cost Q l * exp (j*factor (opt k r)) := by
  induction j with
  | zero =>
    simp only [Nat.cast_zero, zero_mul,exp_zero,mul_one,pow_zero]
    have hl := level_first Q l
    rw [h.len] at hl
    linarith only [hl]
  | succ j ih =>
    have ht' : 4*(2:ℝ)^j*ε ≤ 1 := by rw [pow_succ] at ht; nlinarith [show 0 ≤ (2:ℝ)^j*ε by positivity]
    specialize ih ht'
    have hi := h.increment hc he (by positivity : 0 < 2^j) (by
      push_cast; exact ht')
    have hp : 0 ≤ factor (opt k r) := div_nonneg (by norm_num) (by linarith)
    rw [pow_succ',step,Nat.cast_succ,add_mul (j:ℝ),one_mul,Real.exp_add,← mul_assoc]
    have hu := mul_le_mul_of_nonneg_right ih (show 0 ≤ factor (opt k r) + 1 by positivity)
    have hc' : 0 ≤ opt k r+36 := by linarith
    have hz := h.pos
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
    linarith only [hi,hu]

theorem Near.rate (h : Near k r ε Q l) (hc : 40 ≤ opt k r)
    (he : 0 ≤ ε) (j : ℕ) (ht : 4*(2:ℝ)^j*ε ≤ 1) :
    inc k Q (2^j) ≤ 6*cost Q l*exp (j*factor (opt k r)) := by
  have hi := h.increment hc he (by positivity : 0 < 2^j) (by push_cast; exact ht)
  have hp : 0 ≤ factor (opt k r) := div_nonneg (by norm_num) (by linarith)
  apply hi.trans
  refine (mul_le_mul_of_nonneg_left (h.growth hc he j ht) hp).trans ?_
  rw [← mul_assoc,← mul_assoc]
  have ht' : factor (opt k r)*(opt k r+36) ≤ 6 := by
    rw [factor,div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0 < opt k r-2)]
    linarith
  gcongr
  exact h.pos.le

theorem Near.size_bound (h : Near k r ε Q l) (hc : 40 ≤ opt k r)
    (he : 0 ≤ ε) (j : ℕ) (ht : 4*(2:ℝ)^j*ε ≤ 1) :
    level k Q (2^j) ≤ 33*cost Q l + j*(6*cost Q l*exp (j*factor (opt k r))) := by
  induction j with
  | zero =>
    simpa only [pow_zero,Nat.cast_zero,zero_mul,add_zero,h.len] using level_first Q l
  | succ j ih =>
    have ht' : 4*(2:ℝ)^j*ε ≤ 1 := by rw [pow_succ] at ht; nlinarith [show 0 ≤ (2:ℝ)^j*ε by positivity]
    rw [pow_succ',step,Nat.cast_succ]
    have hp : 0 ≤ factor (opt k r) := div_nonneg (by norm_num) (by linarith)
    have hz := h.pos
    have hm : exp (j*factor (opt k r)) ≤ exp (((j:ℝ)+1)*factor (opt k r)) := by gcongr; linarith
    have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ ((j:ℝ)+1)*(6*cost Q l) by positivity)
    linarith only [ih ht',h.rate hc he j ht',hm']

end
end Projections.Dilate.Many

