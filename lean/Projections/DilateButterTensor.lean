import Projections.DilateButterSubadd

/-! # Permuting internal and external blocks -/
noncomputable section
namespace Projections.Dilate.Butter
open ExactShin Real Projections.Dilate.Dist Projections.Dilate.Split Projections.Dilate.Had
open scoped Classical
variable {G : Type} [AddCommGroup G]

lemma equiv (s : ℕ) (J K f : G →+ G) (W : Dist G) (hf : Function.Injective f)
    (he : ∀ x, f (J x) = K (f x)) : h s J W W = h s K (W.map f) (W.map f) := by
  induction s generalizing G with
  | zero =>
    have hh : (negImage W J).map f = negImage (W.map f) K := by
      ext t
      simp only [negImage,ev_map,map_neg,he]
    rw [h_zero,h_zero,← hh,← map_cv,H_inj _ hf]
  | succ s ih =>
    have hp : Function.Injective (liftMap f) := by
      intro x y eh
      exact Prod.ext (hf (Prod.mk.inj eh).1) (hf (Prod.mk.inj eh).2)
    have ht (x : G × G) : liftMap f (step J x) = step K (liftMap f x) := by
      simp [liftMap_apply,step,he]
    have hh : (W.prod W).map (liftMap f) = (W.map f).prod (W.map f) := prod_map _ _ _ _
    rw [h_succ,h_succ,ih _ _ _ _ hp ht,hh]

lemma tensor_id (J : G →+ G) (W : Dist G) (s : ℕ) :
    h s (liftMap J) (W.prod W) (W.prod W) = 2*h s J W W := by
  induction s generalizing G with
  | zero =>
    change (bg (liftMap J) (W.prod W)).H = 2*(bg J W).H
    rw [bg_lift,H_prod,two_mul]
  | succ s ih =>
    let L (x : (G × G) × G × G) := ((x.1.1,x.2.1),(x.1.2,x.2.2))
    let f : (G × G) × G × G →+ (G × G) × G × G :=
      { toFun := L
        map_zero' := rfl
        map_add' := fun x y => rfl }
    have hl : ((W.prod W).prod (W.prod W)).map f = (W.prod W).prod (W.prod W) := by
      ext t
      simp only [ev_map,ev_prod]
      apply ev_congr
      intro x _
      exact ev_swap _ _ (fun y z => W.ev (fun w => t ((x,z),(y,w))))
    have hf : Function.Injective f := Function.LeftInverse.injective (g:=f) (fun _ => rfl)
    have he (x : (G × G) × G × G) : f (step (liftMap J) x) = liftMap (step J) (f x) := rfl
    rw [h_succ,h_succ s J,equiv s _ _ f _ hf he,hl,ih]
    ring

lemma subadd (J : G →+ G) (W : Dist G) (i s : ℕ) :
    h (i+s) J W W + W.H ≤ h i J W W + h s (AddMonoidHom.id G) W W := by
  induction i generalizing G with
  | zero => rw [zero_add]; exact compose_h J (AddMonoidHom.id G) W s
  | succ i ih =>
    have hh := ih (step J) (W.prod W)
    have he : AddMonoidHom.id (G × G) = liftMap (AddMonoidHom.id G) := rfl
    rw [he,tensor_id,H_prod] at hh
    rw [Nat.succ_add i s,h_succ (i+s) J,h_succ i J]
    linarith only [hh]

end Projections.Dilate.Butter
