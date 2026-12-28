import Projections.DilateSplitLaw

/-! # Gluing two marginal distributions through a joint observation -/

noncomputable section
namespace Projections.Dilate
open Projections.Dilate.Dist
variable {G F : Type} {m : Bool}

/-- Pushing the two coordinates of a coupling through the same map preserves
admissibility for either choice of the coupling class. -/
theorem Joins.both {P Q : Dist G} {W : Dist (G × G)}
    (h : Joins m P Q W) (f : G → F) :
    Joins m (P.map f) (Q.map f) (W.map (fun z => (f z.1,f z.2))) where
  left := by rw [← h.left,map_map,map_map]
  right := by rw [← h.right,map_map,map_map]
  ind := by
    intro hm
    rw [h.ind hm]
    ext t
    simp only [ev_map,ev_prod]

namespace Split

def glue (W : Dist (G × G)) (K : G × G → Dist (F × F)) :=
  (W.joint K).map (fun z => ((z.1.1,z.2.1),(z.1.2,z.2.2)))

private theorem glue_prod (U V : Dist G) (A B : G → Dist F) :
    glue (U.prod V) (fun z => (A z.1).prod (B z.2)) = (U.joint A).prod (V.joint B) := by
  ext t
  simp only [glue,ev_map,ev_joint,ev_prod]
  apply U.ev_congr
  intro u _
  exact ev_swap V (A u) (fun v x => (B v).ev (fun y => t ((u,x),(v,y))))

variable {P Q : Dist (G × F)} {W : Dist (G × G)} {K : G × G → Dist (F × F)}

/-- A coarse coupling followed by couplings of conditional laws gives a coupling
of the original laws. In the independent case the glued law is a product. -/
theorem joins_glue
    (hW : Joins m (P.map Prod.fst) (Q.map Prod.fst) W)
    (hK : ∀ z : G × G, Joins m (P.given z.1) (Q.given z.2) (K z)) :
    Joins m P Q (glue W K) where
  left := by
    ext t
    rw [glue,ev_map,ev_map,ev_joint,← P.ev_given t,← hW.left,ev_map]
    apply W.ev_congr
    intro x _
    rw [← (hK x).left,ev_map]
  right := by
    ext t
    rw [glue,ev_map,ev_map,ev_joint,← Q.ev_given t,← hW.right,ev_map]
    apply W.ev_congr
    intro x _
    rw [← (hK x).right,ev_map]
  ind := by
    intro hm
    have hk : K = fun z => (P.given z.1).prod (Q.given z.2) :=
      funext fun z => (hK z).ind hm
    rw [hk,hW.ind hm,glue_prod,P.joint_given,Q.joint_given]

theorem glue_H [AddCommGroup G] [AddCommGroup F] (W : Dist (G × G)) (K : G × G → Dist (F × F)) :
    W.out.H + W.ev (fun z => (K z).out.H) ≤ (glue W K).out.H := by
  have h : (glue W K).out = (W.joint (fun z => (K z).out)).map
      (fun z => (z.1.1+z.1.2,z.2)) := by
    ext t
    simp only [glue,out,ev_map,ev_joint,Prod.mk_add_mk]
  rw [h]
  exact W.H_coarse _ (fun z => z.1+z.2)

theorem ev_M (hW : Joins m (P.map Prod.fst) (Q.map Prod.fst) W) :
    W.ev (fun z => M (P.given z.1) (Q.given z.2)) =
      M P Q - M (P.map Prod.fst) (Q.map Prod.fst) := by
  have h₁ := P.H_given
  have h₂ := Q.H_given
  rw [← hW.left,ev_map,hW.left] at h₁
  rw [← hW.right,ev_map,hW.right] at h₂
  unfold M
  simp_rw [div_eq_inv_mul]
  unfold ev at *
  rw [W.raw.avg_mul,W.raw.avg_add]
  linarith

end Split
end Projections.Dilate
