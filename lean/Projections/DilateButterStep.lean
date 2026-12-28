import Projections.DilateButterProject

/-! # One more Sylvester level costs at most the independent doubling gain -/
noncomputable section
namespace Projections.Dilate.Butter
open ExactShin Real Projections.Dilate.Dist Projections.Dilate.Split Projections.Dilate.Had
open scoped Classical
variable {G : Type} [AddCommGroup G]

lemma product_cost (W : Dist G) : d (W.prod W) (W.prod W) = 2*d W W := by
  rw [d,d,M_self,M_self,cv_prod,H_prod,H_prod]
  ring

lemma doubling (W : Dist G) (J : G →+ G) (hs : W.sc (-1) = W) :
    h 1 J W W - h 0 J W W ≤ d (bg J W) (bg J W) := by
  have he : negImage (W.cv W) J = (negImage W J).cv (negImage W J) := map_cv W W (-J)
  have hh : ((W.cv (negImage W J)).cv (W.cv (negImage W J))) =
      (W.cv (negImage (W.cv W) J)).cv W := by
    rw [he,cv_assoc,cv_comm W ((negImage W J).cv _),cv_left_comm (negImage W J) W]
  have ha := Had.step_bound W W J hs
  rw [h_succ,h_zero,h_zero,d,M_self,bg,hh]
  linarith only [ha,H_cv_left (W.cv (negImage (W.cv W) J)) W]

theorem slope (W : Dist G) (J : G →+ G) (hs : W.sc (-1) = W)
    (i s : ℕ) {C : ℝ} (hc : 0 ≤ C) (he : best s ≤ C) :
    C * (h (i+1) J W W - h i J W W) + h (i+s) J W W - h i J W W ≤
      (2*C+8)*d W W := by
  induction i generalizing G with
  | zero =>
    rw [zero_add s]
    have ha := step_bound J W s hc he
    have hd := mul_le_mul_of_nonneg_left (doubling W J hs) hc
    rw [h_zero] at hd ⊢
    unfold bg at ha hd
    linarith only [ha,hd]
  | succ i ih =>
    have ht := ih (W.prod W) (step J) (prod_sym hs)
    rw [product_cost] at ht
    rw [Nat.succ_add i s,h_succ (i+1) J,h_succ i J,h_succ (i+s) J]
    linarith only [ht]

end Projections.Dilate.Butter
