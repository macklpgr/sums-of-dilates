import Projections.DilateButterSym

/-! # Product observations and disintegration of a two-row linear map -/
noncomputable section
namespace Projections.Dilate.Butter
open ExactShin Real Projections.Dilate.Dist Projections.Dilate.Split Projections.Dilate.Had
open scoped Classical
variable {G : Type} [AddCommGroup G]

def obs (J : G →+ G) (W : Dist G) := observe W W (-J)
def bg (J : G →+ G) (W : Dist G) := W.cv (negImage W J)

lemma first_obs (J : G →+ G) (W : Dist G) :
    (obs J W).map Prod.fst = bg J W := observe_fst W W (-J)
lemma cost_obs (J : G →+ G) (W : Dist G) : (obs J W).H = W.H+W.H :=
  observe_H _ _ _

lemma self_obs (J : G →+ G) (W : Dist G) : self (obs J W) ≤ 4*d W W := by
  have he : (obs J W).cv ((obs J W).sc (-1)) =
      obs J (W.cv (W.sc (-1))) := by
    unfold obs observe
    rw [← cv_prod,← sc_prod]
    let f : G × G →+ G × G :=
      { toFun := fun z => (z.1 + (-J) z.2,z.2)
        map_zero' := by simp
        map_add' := by
          intro x y
          simp only [Prod.fst_add,Prod.snd_add,map_add,Prod.mk_add_mk]
          congr 1
          abel }
    change _ = ((W.prod W).cv ((W.prod W).sc (-1))).map f
    rw [map_cv]
    have ht : ((W.prod W).sc (-1)).map f = ((W.prod W).map f).sc (-1) := by
      ext r
      simp only [ev_map,ev_sc,neg_one_smul,map_neg]
    rw [ht]
    rfl
  have hs := self_le W W
  unfold self at *
  rw [he,cost_obs,cost_obs]
  linarith only [hs]

lemma bg_lift (J : G →+ G) (W : Dist G) :
    bg (liftMap J) (W.prod W) = (bg J W).prod (bg J W) := by
  rw [bg,bg,negImage,negImage,← prod_cv,← prod_map]
  rfl

lemma retensor (J : G →+ G) (W U : Dist G) (F : G → Dist G)
    (hF : U.joint F = obs J W) :
    (U.prod U).joint (fun z => (F z.1).prod (F z.2)) =
    obs (liftMap J) (W.prod W) := by
  let e (z : (G × G) × G × G) := ((z.1.1,z.2.1),(z.1.2,z.2.2))
  calc
    _ = ((U.joint F).prod (U.joint F)).map e := by
      ext t
      simp only [e,ev_map,ev_joint,ev_prod]
      apply ev_congr
      intro x _
      exact ev_swap _ _ _
    _ = _ := by
      rw [hF]
      ext t
      simp only [e,obs,observe,ev_map,ev_prod,Prod.mk_add_mk,AddMonoidHom.neg_apply,
        liftMap_apply,Prod.neg_mk]
      apply ev_congr
      intro x _
      exact ev_swap _ _ _

end Projections.Dilate.Butter
