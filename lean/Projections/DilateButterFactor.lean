import Projections.DilateButterObserve

/-! # Recovering a composite map from two independent coarse labels -/
noncomputable section
namespace Projections.Dilate.Butter
open ExactShin Real Projections.Dilate.Dist Projections.Dilate.Split Projections.Dilate.Had
open scoped Classical
variable {G : Type} [AddCommGroup G]

def recode (J K : G →+ G) (z : (G × G) × G × G) :=
  ((z.1.1-J z.2.1,z.2.2-J z.1.2),z.2.1-K z.1.2)

lemma recover (J K : G →+ G) (z : (G × G) × G × G) :
    (recode J K z).1.1 + J (recode J K z).2 = z.1.1 - (J.comp K) z.1.2 := by
  simp only [recode,map_sub,AddMonoidHom.comp_apply]
  abel

theorem H_recode (W : Dist G) (J K : G →+ G) :
    (bg (J.comp K) W).H + (W.H+W.H) ≤
      (((W.prod W).prod (W.prod W)).map (recode J K)).H := by
  have h₁ (x y : (G × G) × G × G) (he : recode J K x = recode J K y) :
      x.1.1-(J.comp K) x.1.2 = y.1.1-(J.comp K) y.1.2 := by rw [← recover,he,recover]
  have h₂ (x i j : G × G) (he : recode J K (x,i) = recode J K (x,j)) : i = j := by
    have hi := Prod.mk.inj he
    exact Prod.ext (sub_left_inj.mp hi.2) (sub_left_inj.mp (Prod.mk.inj hi.1).2)
  have ht := H_link (W.prod W) (W.prod W) (recode J K)
    (fun x => x.1-(J.comp K) x.2) h₁ h₂
  have he : (W.prod W).map (fun x => x.1-(J.comp K) x.2) = bg (J.comp K) W := by
    ext t
    simp only [ev_map,ev_prod,bg,ev_cv,negImage,sub_eq_add_neg]
  rwa [he,H_prod] at ht

lemma regroup (J K : G →+ G) (W U : Dist G) (F : G → Dist G)
    (hF : U.joint F = obs J W) :
    (U.prod U).joint (fun z => (F z.1).cv (negImage (F z.2) K)) =
    ((W.prod W).prod (W.prod W)).map (recode J K) := by
  let e (z : (G × G) × G × G) := ((z.1.1,z.2.1),z.1.2-K z.2.2)
  calc
    _ = ((U.joint F).prod (U.joint F)).map e := by
      ext t
      simp only [e,ev_map,ev_joint,ev_prod,ev_cv,negImage,sub_eq_add_neg]
      apply ev_congr
      intro x _
      exact ev_swap _ _ _
    _ = _ := by
      rw [hF]
      ext t
      simp only [e,obs,observe,ev_map,ev_prod,recode,AddMonoidHom.neg_apply,sub_eq_add_neg]
      apply ev_congr
      intro x _
      simpa only [ev_prod,sub_eq_add_neg] using
        (ev_swap (W.prod W) W (fun p y => t ((x-J p.1,p.2-J y),p.1-K y)))

lemma recovery (J K : G →+ G) (W U : Dist G) (F : G → Dist G)
    (hF : U.joint F = obs J W) :
    h 0 (J.comp K) W W + 2*W.H ≤ 2*U.H +
      (U.prod U).ev (fun z => h 0 K (F z.1) (F z.2)) := by
  have hh := H_recode W J K
  rw [← regroup J K W U F hF,H_joint,H_prod,bg] at hh
  simp only [h_zero]
  linarith only [hh]

end Projections.Dilate.Butter
