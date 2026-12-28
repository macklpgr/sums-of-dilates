import Projections.DilateBasic
import Projections.DilateBlockCore

/-! # Two observations with one independent noise variable -/

namespace Projections.Dilate

open ExactShin Projections.Dilate.Dist

variable {α β γ δ τ G : Type} [AddCommGroup G]

/-- A pair of observations determines the desired function of the input.
If the observations also recover the independent noise given the input,
its entropy can be deducted from their total cost. -/
theorem two_channels (P : Dist α) (N : Dist β)
    (t : α → τ) (f : α × β → γ) (g : α × β → δ)
    (hout : ∀ i j, f i = f j → g i = g j → t i.1 = t j.1)
    (hin : ∀ x u v, f (x,u) = f (x,v) → g (x,u) = g (x,v) → u = v) :
    (P.map t).H + N.H ≤ ((P.prod N).map f).H + ((P.prod N).map g).H := by
  have h := two_observations (P.prod N).raw Prod.fst (fun i => t i.1) f g
    (fun _ _ he => congrArg t he) hout (by
      rintro ⟨i,u⟩ ⟨j,v⟩ (he : i = j) hf hg
      subst j
      rw [hin i u v hf hg])
  have h₁ : ent (P.prod N).raw Prod.fst = P.H := by
    rw [← H_map, map_fst]
  have h₂ : ent (P.prod N).raw (fun i => t i.1) = (P.map t).H := by
    rw [← H_map, ← map_map (P.prod N) Prod.fst t, map_fst]
  change _ + (P.prod N).H ≤ _ at h
  rw [h₁, h₂, H_prod] at h
  rw [H_map _ f, H_map _ g]
  linarith only [h]

/-- Cancel the connecting noise by subtraction. The coefficient need not
act injectively on the group. -/
theorem relay (P : Dist α) (N : Dist G) (f g : α → G) (a : ℤ) :
    (P.map (fun x => f x - a • g x)).H + N.H ≤
      ((P.map f).cv (N.sc a)).H + ((P.map g).cv N).H := by
  let F (i : α × G) := f i.1 + a • i.2
  let L (i : α × G) := g i.1 + i.2
  have h₁ : (P.map f).cv (N.sc a) = (P.prod N).map F := by
    apply Dist.ext
    intro φ
    simp only [cv, sc, ev_map, ev_prod, F]
  have h₂ : (P.map g).cv N = (P.prod N).map L := by
    apply Dist.ext
    intro φ
    simp only [cv, ev_map, ev_prod, L]
  rw [h₁,h₂]
  apply two_channels
  · have eq (i : α × G) : f i.1 - a • g i.1 = F i - a • L i := by
      dsimp only [F,L]
      rw [smul_add,add_sub_add_right_eq_sub]
    intro i j hf hg
    rw [eq i,eq j,hf,hg]
  · intro x u v _ h
    exact add_left_cancel h

end Projections.Dilate
