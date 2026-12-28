import Projections.DilateDyad
import Projections.DilateHadMatrix

/-! # Mean entropy of a recursively doubled linear map -/
noncomputable section
namespace Projections.Dilate.Butter
open ExactShin Real Projections.Dilate.Dist Projections.Dilate.Split Projections.Dilate.Had
open scoped Classical
variable {G : Type} [AddCommGroup G]

def h : {G : Type} → [AddCommGroup G] → ℕ → (G →+ G) → Dist G → Dist G → ℝ
  | _, _, 0, J, P, Q => (P.cv (negImage Q J)).H
  | _, _, s+1, J, P, Q => h s (step J) (P.prod P) (Q.prod Q) / 2

@[simp] lemma h_zero (J : G →+ G) (P Q : Dist G) :
    h 0 J P Q = (P.cv (negImage Q J)).H := by rw [h]

lemma h_succ (s : ℕ) (J : G →+ G) (P Q : Dist G) :
    h (s+1) J P Q = h s (step J) (P.prod P) (Q.prod Q) / 2 := by rw [h]

def test (s : ℕ) (P Q : Dist G) :=
  (h s (AddMonoidHom.id G) P Q + h s (AddMonoidHom.id G) Q P) / 2 - M P Q

def liftMap (J : G →+ G) : G × G →+ G × G where
  toFun z := (J z.1,J z.2)
  map_zero' := by simp
  map_add' := by intros; simp

@[simp] lemma liftMap_apply (J : G →+ G) (x : G × G) :
    liftMap J x = (J x.1,J x.2) := rfl

lemma compose (J K : G →+ G) :
    (step (J.comp K)) = (liftMap J).comp (step K) := by
  ext x <;> rfl

lemma step_comp (J : G →+ G) :
    (step (AddMonoidHom.id G)).comp (liftMap J) = step J := by
  ext x <;> simp [step]

lemma h_enlarge (s : ℕ) (J : G →+ G) (P Q X Y : Dist G) :
    h s J P Q ≤ h s J (P.cv X) (Q.cv Y) := by
  induction s generalizing G with
  | zero =>
    have hm : negImage (Q.cv Y) J = (negImage Q J).cv (negImage Y J) :=
      map_cv Q Y (-J)
    rw [h_zero,h_zero,hm,← cv_assoc,cv_right_comm P X]
    exact (H_cv_left _ _).trans (H_cv_left _ _)
  | succ s ih =>
    rw [h_succ,h_succ,← cv_prod,← cv_prod]
    exact div_le_div_of_nonneg_right (ih _ _ _ _ _) (by norm_num)

lemma h_repeat (s : ℕ) (P : Dist G) :
    test s P P = h s (AddMonoidHom.id G) P P - P.H := by
  rw [test,add_self_div_two,M_self]

end Projections.Dilate.Butter
