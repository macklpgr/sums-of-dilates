import Projections.DilateSplitGlue
import Projections.DilateConv

/-! # Splitting a product into a linear observation and free coordinates -/

noncomputable section
namespace Projections.Dilate.Split
open Projections.Dilate.Dist
variable {G F : Type} [AddCommGroup G] [AddCommGroup F] {m : Bool}

/-- Retain the free input and add its image to the pivot. -/
def observe (P : Dist G) (L : Dist F) (f : F →+ G) :=
  (P.prod L).map (fun z => (z.1 + f z.2,z.2))

def pivot (f : F →+ G) (z : G × F) := z.1 - f z.2

theorem observe_fst (P : Dist G) (L : Dist F) (f : F →+ G) :
    (observe P L f).map Prod.fst = P.cv (L.map f) := by
  ext t
  simp only [observe,ev_map,ev_prod,ev_cv]

theorem observe_snd (P : Dist G) (L : Dist F) (f : F →+ G) :
    (observe P L f).map Prod.snd = L := by
  rw [observe,map_map]
  exact map_snd ..

theorem observe_pivot (P : Dist G) (L : Dist F) (f : F →+ G) :
    (observe P L f).map (pivot f) = P := by
  rw [observe,map_map]
  simp only [pivot,add_sub_cancel_right]
  exact map_fst ..

theorem observe_H (P : Dist G) (L : Dist F) (f : F →+ G) :
    (observe P L f).H = P.H + L.H := by
  have h : Function.Injective (fun z : G × F => (z.1 + f z.2,z.2)) := by
    rintro ⟨x,u⟩ ⟨y,v⟩ e
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj e
    change u = v at h₂
    subst v
    exact Prod.ext (add_right_cancel h₁) rfl
  rw [observe,H_inj _ h,H_prod]

theorem observe_M (P Q : Dist G) (L T : Dist F) (f : F →+ G) :
    M (observe P L f) (observe Q T f) = M P Q + M L T := by
  simp only [M,observe_H]
  ring

/-- The entropy of a full sum is bounded by the two sums after undoing the
linear observation. Both projected pair laws remain admissible. -/
theorem unshear {P Q : Dist G} {L T : Dist F} {f : F →+ G}
    {W : Dist ((G × F) × (G × F))}
    (hW : Joins m (observe P L f) (observe Q T f) W) :
    ∃ (U : Dist (G × G)) (V : Dist (F × F)), Joins m P Q U ∧ Joins m L T V ∧
      W.out.H ≤ U.out.H + V.out.H := by
  let U := W.map (fun z => (pivot f z.1,pivot f z.2))
  let V := W.map (fun z => (z.1.2,z.2.2))
  have h₁ := hW.both (pivot f)
  have h₂ := hW.both Prod.snd
  rw [observe_pivot,observe_pivot] at h₁
  rw [observe_snd,observe_snd] at h₂
  refine ⟨U,V,h₁,h₂,?_⟩
  have hu : W.out.map (pivot f) = U.out := by
    unfold U out
    rw [map_map,map_map]
    congr 1
    funext z
    simp only [pivot,Prod.fst_add,Prod.snd_add,map_add]
    abel
  have hv : W.out.map Prod.snd = V.out := by
    unfold V out
    rw [map_map,map_map]
    rfl
  have hi : Function.Injective (fun z : G × F => (pivot f z,z.2)) := by
    rintro ⟨x,u⟩ ⟨y,v⟩ e
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj e
    change u = v at h₂
    subst v
    exact Prod.ext (sub_left_inj.mp h₁) rfl
  have h := W.out.subadd (pivot f) Prod.snd
  rwa [H_inj _ hi,hu,hv] at h

end Projections.Dilate.Split
