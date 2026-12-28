import Projections.DilateControl
import Projections.DilateHadBlocks

/-! # Growth along powers of two under independent near-maximality -/
noncomputable section
namespace Projections.Dilate.Had
open Projections.Dilate.Dist ExactShin
open scoped Classical
variable {G : Type} [AddCommGroup G]

variable {P Q : Dist G} {C : ℝ} {k i j : ℕ}

lemma size (hk : 10 ≤ k) : 25 + 8*k ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k h ih =>
    rw [pow_succ]
    omega

lemma size_real (hk : 10 ≤ k) : 25 + 8*(k:ℝ) ≤ 2^k := by
  exact_mod_cast size hk

def g (P Q : Dist G) (i : ℕ) := (Z P Q (2^i)).H - M P Q

lemma control_one (h : IndControl P Q C (2^(6*k))) (hi : i ≤ 4*k) :
    C * (g P Q (i+1) - g P Q i - d P Q) ≤ d P Q + g P Q i := by
  have ht := h.grow (2^i) (by positivity) (Nat.pow_le_pow_right (by omega) (by omega))
  unfold g
  rw [pow_succ', sub_sub_sub_cancel_right]
  exact ht

lemma control_both (h : IndControl P Q C (2^(6*k))) (hk : 10 ≤ k)
    (hc : (2:ℝ)^k ≤ C) (hi : i ≤ 4*k) :
    g P Q i ≤ (24+2*i)*d P Q ∧
    g P Q (i+1) - g P Q i ≤ 2*d P Q := by
  induction i with
  | zero =>
    have h₀ : g P Q 0 ≤ (24+2*(↑(0:ℕ):ℝ))*d P Q := by simpa [g] using h.init
    refine ⟨h₀,?_⟩
    norm_num at h₀
    have hd := d_nonneg P Q
    have h25 : (25:ℝ) ≤ C := by linarith only [size_real hk,hc,Nat.cast_nonneg (α:=ℝ) k]
    apply le_of_mul_le_mul_left _ h.pos
    linarith only [control_one h hi,h₀,mul_le_mul_of_nonneg_right h25 hd]
  | succ i ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    have hi' : (↑(i+1):ℝ) ≤ 4*k := by exact_mod_cast hi
    have h₀ : g P Q (i+1) ≤ (24 + 2*↑(i+1))*d P Q := by
      push_cast
      linarith only [h₁,h₂]
    refine ⟨h₀,?_⟩
    have h25 : 25 + 2*(↑(i+1):ℝ) ≤ C := by linarith only [size_real hk,hc,hi']
    apply le_of_mul_le_mul_left _ h.pos
    linarith only [control_one h hi,h₀,mul_le_mul_of_nonneg_right h25 (d_nonneg P Q)]

lemma control_fine (h : IndControl P Q C (2^(6*k))) (hk : 10 ≤ k)
    (hc : (2:ℝ)^k ≤ C) (hi : i ≤ 4*k) :
    (2:ℝ)^k * (g P Q (i+1) - g P Q i - d P Q) ≤
      11*k*d P Q := by
  have hd := d_nonneg P Q
  by_cases ha : 0 ≤ g P Q (i+1) - g P Q i - d P Q
  · refine (mul_le_mul_of_nonneg_right hc ha).trans ((control_one h hi).trans ?_)
    have hk' : 10 ≤ (k:ℝ) := by exact_mod_cast hk
    have hi' : (i:ℝ) ≤ 4*k := by exact_mod_cast hi
    have h₀ : 25 + 2*i ≤ 11*(k:ℝ) := by linarith only [hk',hi']
    linarith only [(control_both h hk hc hi).1,mul_le_mul_of_nonneg_right h₀ hd]
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge ha)).trans (by positivity)

lemma packet_gap (h : IndControl P Q C (2^(6*k))) (hk : 10 ≤ k)
    (hc : (2:ℝ)^k ≤ C) (hj : j ≤ k) :
    (2:ℝ)^k * (g P Q (3*k+j) - g P Q (3*k) - j*d P Q) ≤ 11*k*j*d P Q := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ,← Nat.add_assoc]
    linarith only [ih (by omega),control_fine h hk hc (i:=3*k+j) (by omega)]

end Projections.Dilate.Had
