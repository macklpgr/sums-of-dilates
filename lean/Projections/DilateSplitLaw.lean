import Projections.DilateSplitCond
import Projections.DilateBasic

/-! # Entropy under disintegration and partial observation -/

noncomputable section
namespace Projections.Dilate.Dist
open ExactShin
variable {α β γ : Type}

lemma ev_given (P : Dist (α × β)) (t : α × β → ℝ) :
    (P.map Prod.fst).ev (fun a => (P.given a).ev (fun b => t (a,b))) = P.ev t := by
  rw [← ev_joint,P.joint_given]

lemma H_given (P : Dist (α × β)) :
    (P.map Prod.fst).ev (fun a => (P.given a).H) = P.H - (P.map Prod.fst).H := by
  have h := (P.map Prod.fst).H_joint P.given
  rw [P.joint_given] at h
  linarith

lemma bind_given (P : Dist (α × β)) :
    (P.map Prod.fst).bind P.given = P.map Prod.snd := by
  rw [bind,joint_given]

/-- Forgetting part of the conditioning variable cannot decrease the conditional
entropy of the retained second coordinate. -/
theorem H_coarse (P : Dist α) (K : α → Dist β) (u : α → γ) :
    (P.map u).H + P.ev (fun x => (K x).H) ≤
      ((P.joint K).map (fun z => (u z.1,z.2))).H := by
  let L := P.joint K
  let g (z : α × β) := (u z.1,z.2)
  have hf : Factors L.raw (fun z => u z.1) Prod.fst :=
    fun _ _ _ _ e => congrArg u e
  have hg : Factors L.raw (fun z => u z.1) g :=
    fun _ _ _ _ e => congrArg Prod.fst e
  have hr : L.H ≤ ent L.raw (fun z => (z.1,g z)) := by
    apply ent_le_of_factor (f:=id)
    intro x _ y _ h
    exact congrArg (fun z : α × γ × β => (z.1,z.2.2)) h
  have hL : L.map Prod.fst = P := by
    ext t
    simp only [L,ev_map,ev_joint,ev_const]
  have h := ent_submod hf hg
  have hfst : ent L.raw Prod.fst = P.H := by rw [← H_map,hL]
  have hu : ent L.raw (fun z => u z.1) = (P.map u).H := by
    rw [← H_map,← map_map L Prod.fst u,hL]
  have he : L.H = P.H + P.ev (fun x => (K x).H) := P.H_joint K
  change _ ≤ (L.map g).H
  rw [H_map L g]
  linarith

/-- Entropy is concave on finite mixtures of finite distributions. -/
theorem H_mix (P : Dist α) (K : α → Dist β) :
    P.ev (fun x => (K x).H) ≤ (P.bind K).H := by
  have h := H_coarse P K (fun _ => ())
  have he : ((P.joint K).map (fun z => ((),z.2))).H ≤ (P.bind K).H := by
    simpa only [bind,map_map] using (P.bind K).H_map_le (fun b => ((),b))
  exact (le_add_of_nonneg_left (P.map (fun _ => ())).H_nonneg).trans (h.trans he)

/-- The entropy of a pair is bounded by the sum of its marginal entropies. -/
lemma H_pair_marginals (P : Dist (α × β)) :
    P.H ≤ (P.map Prod.fst).H + (P.map Prod.snd).H := by
  have h := H_mix (P.map Prod.fst) P.given
  rw [H_given,bind_given] at h
  linarith

end Projections.Dilate.Dist
