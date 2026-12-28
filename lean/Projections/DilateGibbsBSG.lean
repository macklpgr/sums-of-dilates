import Projections.DilateSplitLaw
import Projections.DilatePrice

/-! # The entropy of a conditional difference

Share one coordinate of a pair, duplicating the other conditionally.
The difference of the duplicate coordinates is readable both from
the coordinates and from their respective sums with the shared one.
-/

noncomputable section
open Finset Real
namespace Projections.Dilate.Gibbs
open Projections.Dilate.Dist ExactShin
open scoped Classical

variable {α G : Type} [AddCommGroup G]

def clone (P : Dist (G × G)) : Dist (G × G × G) :=
  (P.map Prod.fst).joint (fun y => (P.given y).prod (P.given y))

def diff (Q : Dist G) := (Q.prod Q).map (fun z => z.1-z.2)

def left (w : G × G × G) := w.2
def right (w : G × G × G) := (w.1+w.2.1,w.1+w.2.2)
def delta (w : G × G × G) := w.2.1-w.2.2

omit [AddCommGroup G] in
lemma clone_H (P : Dist (G × G)) :
    (clone P).H = 2*P.H - (P.map Prod.fst).H := by
  rw [clone,H_joint]
  simp only [H_prod,ev,FinProb.avg_add]
  have h := H_given P
  unfold ev at h
  linarith

omit [AddCommGroup G] in
lemma clone_left (P : Dist (G × G)) :
    ((clone P).map left).H ≤ 2*(P.map Prod.snd).H := by
  have hx : (((clone P).map left).map Prod.fst) = P.map Prod.snd := by
    ext t
    simp only [clone,left,ev_map,ev_joint,ev_prod,ev_const]
    simpa only [ev_map] using ev_given P (fun z => t z.2)
  have hy : (((clone P).map left).map Prod.snd) = P.map Prod.snd := by
    ext t
    simp only [clone,left,ev_map,ev_joint,ev_prod,ev_const]
    simpa only [ev_map] using ev_given P (fun z => t z.2)
  simpa only [hx,hy,two_mul] using H_pair ((clone P).map left)

lemma clone_right (P : Dist (G × G)) :
    ((clone P).map right).H ≤ 2*P.out.H := by
  have hx : (((clone P).map right).map Prod.fst) = P.out := by
    ext t
    simp only [clone,right,Dist.out,ev_map,ev_joint,ev_prod,ev_const]
    simpa only [ev_map] using ev_given P (fun z => t (z.1+z.2))
  have hy : (((clone P).map right).map Prod.snd) = P.out := by
    ext t
    simp only [clone,right,Dist.out,ev_map,ev_joint,ev_prod,ev_const]
    simpa only [ev_map] using ev_given P (fun z => t (z.1+z.2))
  simpa only [hx,hy,two_mul] using H_pair ((clone P).map right)

lemma clone_common (P : Dist (G × G)) :
    ((clone P).map delta).H + (clone P).H ≤
    ((clone P).map left).H + ((clone P).map right).H := by
  have hl : Factors (clone P).raw delta left :=
    fun _ _ _ _ h => congrArg (fun t => t.1-t.2) h
  have hr : Factors (clone P).raw delta right := by
    intro x _ y _ h
    simpa only [right,delta,add_sub_add_left_eq_sub] using
      congrArg (fun t : G × G => t.1-t.2) h
  have hi : Function.Injective (fun z : G × G × G => (left z,right z)) := by
    rintro ⟨a,x,y⟩ ⟨b,u,v⟩ h
    simp only [left,right,Prod.mk.injEq] at h
    obtain ⟨⟨rfl,rfl⟩,hu,_⟩ := h
    rw [add_right_cancel hu]
  have h := ent_submod hl hr
  rw [←H_map,←H_map,←H_map,←H_map,H_inj _ hi] at h
  linarith

theorem conditional_difference (P : Dist (G × G)) :
    (P.map Prod.fst).ev (fun y => (diff (P.given y)).H) ≤
      2*(P.map Prod.snd).H+2*P.out.H-2*P.H+(P.map Prod.fst).H := by
  have h : (P.map Prod.fst).bind (fun y => diff (P.given y)) = (clone P).map delta := by
    ext f
    simp only [diff,delta,clone,ev_map,ev_bind,ev_joint,ev_prod]
  have hm := H_mix (P.map Prod.fst) (fun y => diff (P.given y))
  rw [h] at hm
  linarith only [hm,clone_common P,clone_H P,clone_left P,clone_right P]

end Projections.Dilate.Gibbs
