import Projections.DilateIndLowerGibbs

/-! # Second moments of independent differences along dyadic convolutions -/
noncomputable section
namespace Projections.Dilate.IndLower
open ExactShin Real Finset Projections.Dilate.Dist
open scoped Classical

def diff (P : Dist ℤ) := P.cv (P.sc (-1))

lemma centered (P : Dist ℤ) : (diff P).ev (fun x => (x:ℝ)) = 0 := by
  simp only [diff,ev_cv,ev_sc,neg_one_smul,Int.cast_add,Int.cast_neg,← sub_eq_add_neg,Dist.ev,
    FinProb.avg_sub,FinProb.avg_const,sub_self]

lemma second_cv (P : Dist ℤ) (h : P.ev (fun x => (x:ℝ)) = 0) :
    second (P.cv P) = 2*second P := by
  have he (x y : ℤ) : ((x+y:ℤ):ℝ)^2 = (x:ℝ)^2 + (2*x)*y + (y:ℝ)^2 := by push_cast; ring
  unfold Dist.ev at h
  simp only [second,ev_cv,he,Dist.ev,FinProb.avg_add,FinProb.avg_mul,FinProb.avg_const,h,
    mul_zero,add_zero,two_mul]

lemma diff_cv (P : Dist ℤ) : diff (P.cv P) = (diff P).cv (diff P) := by
  rw [diff,sc_cv,cv_assoc,cv_left_comm P (P.sc (-1)),← cv_assoc]
  rfl

def dyadic (P : Dist ℤ) : ℕ → Dist ℤ
  | 0 => P
  | j+1 => (dyadic P j).cv (dyadic P j)

lemma second_dyadic (P : Dist ℤ) (j : ℕ) :
    second (diff (dyadic P j)) = (2:ℝ)^j * second (diff P) := by
  induction j with
  | zero => rw [dyadic,pow_zero,one_mul]
  | succ j ih =>
    rw [dyadic,diff_cv,second_cv _ (centered _),ih,pow_succ]
    ring

lemma second_interval (P : Dist ℤ) {N : ℕ} (h : P.raw.supp ⊆ interval N) :
    second (diff P) ≤ (N:ℝ)^2 := by
  rw [second,diff,ev_cv]
  apply le_trans _ (P.ev_const _).le
  apply ev_mono
  intro x hx
  rw [ev_sc]
  apply le_trans _ (P.ev_const _).le
  apply ev_mono
  intro y hy
  have h₁ := h hx
  have h₂ := h hy
  simp only [interval,mem_Ico] at h₁ h₂
  rw [neg_one_smul,Int.cast_add,Int.cast_neg,← sub_eq_add_neg,← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [← Int.cast_sub,← Int.cast_abs]
  exact_mod_cast (show |x-y| ≤ (N:ℤ) by rw [abs_le]; omega)

theorem H_dyadic (P : Dist ℤ) {N : ℕ} (hN : 0 < N)
    (h : P.raw.supp ⊆ interval N) (n : ℕ) :
    (dyadic P (2*n)).H ≤ log N + (n+3:ℝ)*log 2 := by
  have hv : second (diff (dyadic P (2*n))) ≤ ((↑(2^n*N:ℕ)):ℝ)^2 := by
    rw [second_dyadic,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow,
      ← pow_mul,mul_comm n]
    exact mul_le_mul_of_nonneg_left (second_interval P h) (by positivity)
  have he := H_bound (diff (dyadic P (2*n))) (by positivity) hv
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,log_mul (by positivity) (by positivity),log_pow] at he
  apply (H_cv_left _ _).trans (le_trans he _)
  exact le_of_eq (by ring)

end Projections.Dilate.IndLower
