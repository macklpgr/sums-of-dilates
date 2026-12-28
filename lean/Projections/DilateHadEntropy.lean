import Projections.DilateConv
import Projections.DilateBlockCore

/-! # Entropy of two successive integer-linear transforms -/
noncomputable section
namespace Projections.Dilate.Had
open Projections.Dilate.Dist ExactShin
open scoped Classical
variable {G : Type} [AddCommGroup G]

def negImage (W : Dist G) (J : G →+ G) := W.map (fun v => -J v)

lemma triple (W : Dist G) (J : G →+ G) :
    (W.cv (negImage W (J.comp J))).H + W.H ≤
      2 * (W.cv (negImage W J)).H := by
  let P := (W.prod W).prod W
  let x (i : (G × G) × G) := i.1
  let t (i : (G × G) × G) := i.1.1 - J (J i.1.2)
  let f (i : (G × G) × G) := i.1.1 - J i.2
  let g (i : (G × G) × G) := i.2 - J i.1.2
  have ht : P.map t = W.cv (negImage W (J.comp J)) := by
    apply Dist.ext
    intro u
    simp only [P,t,cv,negImage,ev_map,ev_prod,ev_const,AddMonoidHom.comp_apply,sub_eq_add_neg]
  have hf : P.map f = W.cv (negImage W J) := by
    apply Dist.ext
    intro u
    simp only [P,f,cv,negImage,ev_map,ev_prod,ev_const,sub_eq_add_neg]
  have hg : P.map g = W.cv (negImage W J) := by
    apply Dist.ext
    intro u
    simp only [P,g,cv,negImage,ev_map,ev_prod,ev_const,sub_eq_add_neg]
    exact ev_swap W W (fun v n => u (n + -J v))
  have h := two_observations P.raw x t f g
    (fun i j h => by unfold t; rw [show i.1 = j.1 from h]) (by
      intro i j he hq
      have hu (p) : t p = f p + J (g p) := by
        unfold t f g
        rw [map_sub]
        abel
      rw [hu i,hu j,he,hq]) (by
      intro i j he _ hq
      refine Prod.ext he ?_
      unfold g at hq
      rw [show i.1 = j.1 from he] at hq
      exact sub_left_inj.mp hq)
  have hx : P.map x = W.prod W := map_fst ..
  rw [← H_map,← H_map,← H_map,← H_map,← H_map,ht,hf,hg,hx,map_id] at h
  unfold P at h
  rw [H_prod,H_prod] at h
  linarith

end Projections.Dilate.Had
