import Projections.DilateBase

/-! # Conditional distributions of the second coordinate of a finite law -/

noncomputable section
namespace Projections.Dilate.Dist
open ExactShin Finset Real
open scoped Classical
variable {α β : Type}

private def fiber (P : Dist (α × β)) (a : α) :=
  P.raw.supp.filter (fun x => x.1 = a)

private def restrictSnd (P : Dist (α × β)) (a : α) (ha : 0 < P.raw.push Prod.fst a) :
    Dist β where
  raw := {
    supp := (fiber P a).image Prod.snd
    w := fun b => P.raw.w (a,b) / P.raw.push Prod.fst a
    nonneg := fun _ => div_nonneg (P.raw.nonneg _) ha.le
    total := by
      have hi : Set.InjOn Prod.snd (↑(fiber P a) : Set (α × β)) := by
        intro x hx y hy e
        exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) e
      simp only [sum_image hi,div_eq_mul_inv,← sum_mul]
      have h : ∑ x ∈ fiber P a, P.raw.w (a,x.2) = P.raw.push Prod.fst a := by
        refine sum_congr rfl ?_
        rintro ⟨i,j⟩ hx
        have he : i = a := (mem_filter.mp hx).2
        rw [he]
      rw [h,mul_inv_cancel₀ ha.ne']
    outside := by
      intro b hb
      have h : (a,b) ∉ P.raw.supp := fun h =>
        hb (mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨h,rfl⟩,rfl⟩)
      rw [P.raw.outside _ h,zero_div] }
  pos := by
    intro b hb
    obtain ⟨⟨i,j⟩,hx,rfl⟩ := mem_image.mp hb
    have he : i = a := (mem_filter.mp hx).2
    subst i
    exact div_pos (P.pos _ (mem_filter.mp hx).1) ha

/-- The law of the second coordinate given the first. On null fibers we use
the unconditional second marginal, so no inhabitance assumptions are needed. -/
def given (P : Dist (α × β)) (a : α) : Dist β :=
  if ha : 0 < P.raw.push Prod.fst a then restrictSnd P a ha else P.map Prod.snd

lemma given_weight (P : Dist (α × β)) (a : α) (b : β) :
    (P.map Prod.fst).raw.w a * (P.given a).raw.w b = P.raw.w (a,b) := by
  change P.raw.push Prod.fst a * _ = _
  unfold given
  split
  next h => exact mul_div_cancel₀ _ h.ne'
  next h =>
    have hz := le_antisymm (le_of_not_gt h) (P.raw.push_nonneg Prod.fst a)
    have he : (a,b) ∉ P.raw.supp :=
      fun hab => h (P.raw.push_pos Prod.fst _ hab (P.pos _ hab))
    rw [hz,zero_mul,P.raw.outside _ he]

private lemma eq_weight {P Q : Dist α} (h : ∀ x, P.raw.w x = Q.raw.w x) : P = Q := by
  have hs : P.raw.supp = Q.raw.supp := by
    ext x
    constructor
    · intro hx
      by_contra hq
      exact (P.pos x hx).ne' ((h x).trans (Q.raw.outside _ hq))
    · intro hx
      by_contra hp
      exact (Q.pos x hx).ne' ((h x).symm.trans (P.raw.outside _ hp))
  have hw := funext h
  obtain ⟨⟨p,a,_,_,_⟩,_⟩ := P
  obtain ⟨⟨q,b,_,_,_⟩,_⟩ := Q
  change p = q at hs
  change a = b at hw
  subst q b
  rfl

/-- Recombining a marginal with its conditional laws recovers the full law. -/
theorem joint_given (P : Dist (α × β)) :
    (P.map Prod.fst).joint P.given = P :=
  eq_weight fun x => P.given_weight x.1 x.2

end Projections.Dilate.Dist
