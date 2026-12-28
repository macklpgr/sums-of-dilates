import Projections.DilateButterTensor

/-! # The Hadamard estimate up to half the target exponent -/
noncomputable section
namespace Projections.Dilate.Butter
open ExactShin Real Projections.Dilate.Dist Projections.Dilate.Split
open scoped Classical
variable {G : Type} [AddCommGroup G]

def cost (W : Dist G) (j : ℕ) := h j (AddMonoidHom.id G) W W - W.H

structure Record (W : Dist G) (t : ℕ) : Prop where
  high : (t:ℝ) ≤ best t
  bound : ∀ s : ℕ, s < t → best s - s ≤ best t - t
  symm : W.sc (-1) = W
  opt : (best t - 24) * d W W < cost W t

variable {W : Dist G} {t : ℕ}

lemma Record.diff (h : Record W t) {j : ℕ} (hj : j ≤ t) :
    (best t - j) * (cost W (j+1) - cost W j) + (cost W t - cost W j) ≤
      (2*(best t - j)+8)*d W W := by
  have hf : (j:ℝ) ≤ t := by exact_mod_cast hj
  have h₁ : 0 ≤ best t - j := sub_nonneg.mpr (hf.trans h.high)
  have h₂ : best (t-j) ≤ best t - j := by
    rcases eq_or_ne j 0 with he|he
    · simp only [he,tsub_zero,Nat.cast_zero,le_refl]
    have hc := h.bound (t-j) (by omega)
    rw [Nat.cast_sub hj] at hc
    linarith only [hc]
  have hh := slope W (AddMonoidHom.id G) h.symm j (t-j) h₁ h₂
  rw [Nat.add_sub_of_le hj] at hh
  unfold cost
  linarith only [hh]

theorem Record.iterate (h : Record W t) {j : ℕ} (hj : j ≤ t) :
    (best t - j + 1) * (cost W j - j * d W W + 32*d W W) ≤
      (best t + 1) * (33*d W W) := by
  induction j with
  | zero =>
    have h₀ : cost W 0 = d W W := by
      have he : Had.negImage W (AddMonoidHom.id G) = W := by
        simpa only [Had.negImage,sc,AddMonoidHom.id_apply,neg_one_smul] using h.symm
      rw [cost,h_zero,he,d,M_self]
    rw [Nat.cast_zero,zero_mul,sub_zero,sub_zero]
    have hC := le_trans (Nat.cast_nonneg (α:=ℝ) t) h.high
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [h₀]
  | succ j ih =>
    have he : j ≤ t := by omega
    rw [Nat.cast_succ]
    linarith only [h.opt,ih he,h.diff he]

theorem Record.half (h : Record W t) {j : ℕ} (hj : 2*j ≤ t+1) :
    cost W j ≤ (j+34:ℝ) * d W W := by
  have hh : 2*(j:ℝ) ≤ t+1 := by exact_mod_cast hj
  have hp : 0 < best t - j + 1 := by linarith [h.high,Nat.cast_nonneg (α:=ℝ) t]
  have hm : best t + 1 ≤ 2*(best t - j + 1) := by linarith only [hh,h.high]
  have ha := mul_le_mul_of_nonneg_right hm (show 0 ≤ 33*d W W from
    mul_nonneg (by norm_num) (d_nonneg _ _))
  apply le_of_mul_le_mul_left _ hp
  linarith only [ha,h.iterate (j:=j) (by omega)]

theorem Record.full (h : Record W t) : cost W t ≤ (t+68:ℝ) * d W W := by
  let i := t / 2
  let j := t - i
  have hi : 2*i ≤ t+1 := by unfold i; omega
  have hj : 2*j ≤ t+1 := by unfold j i; omega
  have ht : i+j = t := by unfold j i; omega
  have hh := subadd (AddMonoidHom.id G) W i j
  rw [ht] at hh
  have h₀ : ((i:ℝ)+j)*d W W = t * d W W := by rw [← Nat.cast_add,ht]
  have h₁ := h.half hi
  have h₂ := h.half hj
  unfold cost at *
  linarith only [hh,h₀,h₁,h₂]

end Projections.Dilate.Butter
