import Projections.DilateDyadRows

/-! # The dyadic increment estimate up to half the target exponent -/
noncomputable section
namespace Projections.Dilate.Dyad
open ExactShin Real Projections.Dilate.Dist Projections.Dilate.Split
open scoped Classical
variable {G : Type} [AddCommGroup G]

def C (t : ℕ) := best true 1 (-(2:ℤ)^t)
def cost (W : Dist G) (j : ℕ) := (bg W (2^j)).H - W.H

structure Record (W : Dist G) (t : ℕ) : Prop where
  high : (t:ℝ) ≤ C t
  bound : ∀ s : ℕ, s < t → C s - s ≤ C t - t
  opt : (C t - 7) * D true W W < cost W t

variable {W : Dist G} {t : ℕ}

lemma Record.diff (h : Record W t) {j : ℕ} (hj : j ≤ t) :
    (C t - j) * (cost W (j+1) - cost W j) + (cost W t - cost W j) ≤
      (2*(C t - j)+4)*D true W W := by
  have hf : (j:ℝ) ≤ t := by exact_mod_cast hj
  have h₁ : 0 ≤ C t - j := sub_nonneg.mpr (hf.trans h.high)
  have h₂ : C (t-j) ≤ C t - j := by
    rcases eq_or_ne j 0 with he|he
    · simp only [he,tsub_zero,Nat.cast_zero,le_refl]
    have hc := h.bound (t-j) (by omega)
    rw [Nat.cast_sub hj] at hc
    linarith only [hc]
  have hh := step W (2^j) (2^(t-j)) h₁ h₂
  rw [← pow_add, Nat.add_sub_of_le hj, ← pow_succ'] at hh
  unfold cost
  linarith only [hh]

theorem Record.iterate (h : Record W t) {j : ℕ} (hj : j ≤ t) :
    (C t - j + 1) * (cost W j - j * D true W W + 11*D true W W) ≤
      (C t + 1) * (13*D true W W) := by
  induction j with
  | zero =>
    have h₀ : cost W 0 ≤ 2 * D true W W := by
      rw [cost,bg,pow_zero]
      exact (self_le W W).trans (mul_le_mul_of_nonneg_left (d_le_D _ _ _) (by norm_num))
    rw [Nat.cast_zero,zero_mul,sub_zero,sub_zero]
    have hC := best_nn true 1 (-(2:ℤ)^t)
    change 0 ≤ C t at hC
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [h₀]
  | succ j ih =>
    have he : j ≤ t := by omega
    rw [Nat.cast_succ]
    linarith only [h.opt,ih he,h.diff he]

theorem Record.half (h : Record W t) {j : ℕ} (hj : 2*j ≤ t+1) :
    cost W j ≤ (j+15:ℝ) * D true W W := by
  have hh : 2*(j:ℝ) ≤ t+1 := by exact_mod_cast hj
  have hp : 0 < C t - j + 1 := by linarith [h.high,Nat.cast_nonneg (α:=ℝ) t]
  have hm : C t + 1 ≤ 2*(C t - j + 1) := by linarith only [hh,h.high]
  have ha := mul_le_mul_of_nonneg_right hm (show 0 ≤ 13*D true W W from
    mul_nonneg (by norm_num) (D_nonneg _ _ _))
  apply le_of_mul_le_mul_left _ hp
  linarith only [ha,h.iterate (j:=j) (by omega)]

theorem Record.full (h : Record W t) : cost W t ≤ (t+30:ℝ) * D true W W := by
  let i := t / 2
  let j := t - i
  have hi : 2*i ≤ t+1 := by unfold i; omega
  have hj : 2*j ≤ t+1 := by unfold j i; omega
  have ht : i+j = t := by unfold j i; omega
  have hh := subadd W (2^i) (2^j)
  rw [← pow_add,ht] at hh
  have h₀ : ((i:ℝ)+j)*D true W W = t * D true W W := by rw [← Nat.cast_add,ht]
  have h₁ := h.half hi
  have h₂ := h.half hj
  unfold cost at *
  linarith only [hh,h₀,h₁,h₂]

end Projections.Dilate.Dyad
