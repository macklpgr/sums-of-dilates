import Projections.DilateControl

namespace Projections.Dilate

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

open Projections.Dilate.Dist

theorem noise_neg (P Q : Dist G) : (noise P Q).sc (-1) = noise P Q := by
  rw [noise,sc_cv,sc_sc,neg_mul_neg,one_mul,sc_one,cv_comm]

theorem Z_neg (P Q : Dist G) (n : ℕ) : (Z P Q n).sc (-1) = Z P Q n := by
  rw [Z,sc_rep,noise_neg]

theorem Z_add (P Q : Dist G) (m n : ℕ) :
    Z P Q (m+n) = (Z P Q m).cv (Z P Q n) := rep_add _ _ _

theorem Z_rep (P Q : Dist G) (m n : ℕ) : (Z P Q m).rep n = Z P Q (n*m) := by
  induction n with
  | zero => rw [zero_mul]; rfl
  | succ n ih => rw [rep_succ,ih,Nat.succ_mul,Z_add]

theorem Z_mono (P Q : Dist G) {m n : ℕ} (h : m ≤ n) : (Z P Q m).H ≤ (Z P Q n).H := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Z_add]
  exact H_cv_left _ _

theorem Z_diff (P Q : Dist G) {m n : ℕ} (h : m ≤ n) (t : ℕ) :
    (Z P Q (n+t)).H - (Z P Q n).H ≤ (Z P Q (m+t)).H - (Z P Q m).H := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Z_add P Q (m+s),Z_add P Q m s,Z_add P Q m t]
  exact H_cv_mono _ _ _

theorem Z_unit (P Q : Dist G) (n t : ℕ) :
    (Z P Q (n+t)).H - (Z P Q n).H ≤
      t * ((Z P Q (n+1)).H - (Z P Q n).H) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := Z_diff P Q (Nat.le_add_right n t) 1
    rw [Nat.cast_succ, add_mul,one_mul]
    rw [← Nat.add_assoc]
    linarith

theorem Z_unit_lower (P Q : Dist G) (n t : ℕ) :
    t * ((Z P Q (n+t+1)).H - (Z P Q (n+t)).H) ≤
      (Z P Q (n+t)).H - (Z P Q n).H := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := Z_diff P Q (Nat.le_succ (n+t)) 1
    rw [Nat.cast_succ,← Nat.add_assoc n t 1]
    have ht := mul_le_mul_of_nonneg_left h (show 0 ≤ (t:ℝ) + 1 by positivity)
    linarith

theorem Z_inc (P Q : Dist G) (n t : ℕ) :
    (n:ℝ) * ((Z P Q (2*n+t)).H - (Z P Q (2*n)).H) ≤
      t * ((Z P Q (2*n)).H - (Z P Q n).H) := by
  rw [two_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (Z_unit P Q (n+n) t) (by positivity))
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (Z_unit_lower P Q n n) (by positivity)

end
end Projections.Dilate

