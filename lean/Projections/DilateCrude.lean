import Projections.DilatePrice
import Projections.DilateBlockDigits

namespace Projections.Dilate

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

open Projections.Dilate.Dist

theorem twice (P Q : Dist G) :
    (P.cv (P.sc (-2))).H - P.H ≤ 6*d P Q := by
  let W := P.prod P
  let f (x : G × G) := x.1-x.2
  let g (x : G × G) := -x.2
  have h := relay W P f g (-1)
  have hf : W.map f = P.cv (P.sc (-1)) := by
    ext t
    simp only [W,f,ev_cv,ev_sc,ev_map,ev_prod,neg_one_smul,sub_eq_add_neg]
  have hg : W.map g = P.sc (-1) := by
    ext t
    simp only [W,g,ev_sc,ev_map,ev_prod,neg_one_smul,ev_const]
  have ht : W.map (fun x => f x - (-1:ℤ) • g x) = P.cv (P.sc (-2)) := by
    ext t
    simp only [W,f,g,ev_cv,ev_sc,ev_map,ev_prod,neg_smul,two_smul]
    apply ev_congr
    intro x _
    apply ev_congr
    intro y _
    congr 1
    abel
  rw [ht,hf,hg,cv_comm (P.sc (-1)) P] at h
  have hs := self_le P Q
  unfold self at hs
  linarith [P.H_cv_mono (P.sc (-1)) (P.sc (-1))]

theorem signed_left (P Q : Dist G) (e : ℤ) (he : e.natAbs < 2) :
    (P.cv (P.sc e)).H - P.H ≤ 3*d P Q := by
  obtain he|he|he : e = -1 ∨ e = 0 ∨ e = 1 := by omega
  · rw [he]
    have h := self_le P Q
    unfold self at h
    linarith [d_nonneg P Q]
  · rw [he,sc_zero,cv_zero]
    linarith [d_nonneg P Q]
  · rw [he,sc_one]
    exact double_le P Q

theorem signed_right (P Q : Dist G) (e : ℤ) (he : e.natAbs < 2) :
    (P.cv (Q.sc e)).H - P.H ≤ 3*d P Q := by
  obtain he|he|he : e = -1 ∨ e = 0 ∨ e = 1 := by omega
  · rw [he]
    linarith [mixed_le P Q,H_left' P Q]
  · rw [he,sc_zero,cv_zero]
    linarith [d_nonneg P Q]
  · rw [he,sc_one]
    have hh : (P.cv Q).H = M P Q + d P Q := by unfold d; ring
    linarith [H_left' P Q,d_nonneg P Q]

theorem crude_target (P Q : Dist G) {a b : ℤ} {n : ℕ}
    (ha : a.natAbs < 2^n) (hb : b.natAbs < 2^n) :
    ((P.sc a).cv (Q.sc b)).H ≤ M P Q + (1 + 12*n)*d P Q := by
  have h := blocks P Q P (by decide : 1 ≤ 2) ha hb
    (show 0 ≤ 12 * d P Q by exact mul_nonneg (by norm_num) (d_nonneg P Q))
  have hh (e f : ℤ) (he : e.natAbs < 2) (hf : f.natAbs < 2) :
      (((P.cv (P.sc (-2))).cv (P.sc e)).cv (Q.sc f)).H ≤ P.H + 12*d P Q := by
    have h₁ := H_cv_mono P (P.sc (-2)) (P.sc e)
    have h₂ := H_cv_mono P ((P.sc (-2)).cv (P.sc e)) (Q.sc f)
    rw [← cv_assoc P] at h₂
    linarith [twice P Q,signed_left P Q _ he,signed_right P Q _ hf]
  specialize h hh
  linarith [H_left P Q]

theorem crude (m : Bool) (P Q : Dist G) {a b : ℤ} {n : ℕ}
    (ha : a.natAbs < 2^n) (hb : b.natAbs < 2^n) :
    R a b P Q ≤ (1 + 12*n)*D m P Q := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (d_le_D m P Q) (by positivity))
  unfold R
  linarith [crude_target P Q ha hb,crude_target P Q hb ha]

end
end Projections.Dilate

