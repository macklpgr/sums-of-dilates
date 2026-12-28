import Projections.DilateSplitProject

/-! # Data processing for independent observations -/

noncomputable section
namespace Projections.Dilate
open Projections.Dilate.Dist ExactShin
variable {α β γ : Type}

/-- Observing a deterministic image of the sampled variable loses at most the
information that the mixture index had about the original sample. -/
theorem Dist.mixture_processing (P : Dist α) (K : α → Dist β) (f : β → γ) :
    ((P.bind K).map f).H + P.ev (fun a => (K a).H) ≤
      (P.bind K).H + P.ev (fun a => ((K a).map f).H) := by
  let L := P.joint K
  let g (z : α × β) := (z.1,f z.2)
  have h₁ : Factors L.raw (fun z => f z.2) Prod.snd :=
    fun _ _ _ _ e => congrArg f e
  have h₂ : Factors L.raw (fun z => f z.2) g :=
    fun _ _ _ _ e => congrArg Prod.snd e
  have h := ent_submod h₁ h₂
  have hi : Function.Injective (fun z => (z.2,g z)) := by
    intro x y he
    exact congrArg (fun t : β × α × γ => (t.2.1,t.1)) he
  have hg : L.map g = P.joint (fun a => (K a).map f) := by
    ext t
    simp only [L,g,ev_map,ev_joint]
  rw [← H_map,← H_map,← H_map,← H_map,H_inj _ hi,hg,H_joint,
      ← map_map L Prod.snd f] at h
  change ((L.map Prod.snd).map f).H + _ ≤ (L.map Prod.snd).H + _
  linarith only [h,show L.H = _ from P.H_joint K]

namespace Split
variable {G F : Type}

private theorem independent_mix (P Q : Dist (G × F)) :
    ((P.map Prod.fst).prod (Q.map Prod.fst)).bind
      (fun z => (P.given z.1).prod (Q.given z.2)) =
    (P.map Prod.snd).prod (Q.map Prod.snd) := by
  ext t
  rw [← P.bind_given,← Q.bind_given]
  simp only [ev_bind,ev_prod]
  apply (P.map Prod.fst).ev_congr
  intro u _
  exact ev_swap (Q.map Prod.fst) (P.given u) (fun v x => (Q.given v).ev (fun y => t (x,y)))

variable [AddCommGroup F]

private theorem target (a b : ℤ) (P Q : Dist F) :
    (P.prod Q).map (fun z => a • z.1+b • z.2) = (P.sc a).cv (Q.sc b) := by
  ext t
  simp only [ev_cv,ev_sc,ev_map,ev_prod]

theorem independent_orientation (a b : ℤ) {P Q : Dist (G × F)} {W : Dist (G × G)}
    (hW : Joins false (P.map Prod.fst) (Q.map Prod.fst) W) :
    (((P.map Prod.snd).sc a).cv ((Q.map Prod.snd).sc b)).H +
      W.ev (fun z => (P.given z.1).H + (Q.given z.2).H) ≤
    (P.map Prod.snd).H + (Q.map Prod.snd).H +
      W.ev (fun z => (((P.given z.1).sc a).cv ((Q.given z.2).sc b)).H) := by
  have h := W.mixture_processing (fun z => (P.given z.1).prod (Q.given z.2))
    (fun z => a • z.1 + b • z.2)
  rw [hW.ind rfl] at h ⊢
  simpa only [independent_mix,H_prod,target] using h

end Split
end Projections.Dilate
