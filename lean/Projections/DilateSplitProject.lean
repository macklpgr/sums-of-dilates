import Projections.DilateSplitPivot
import Projections.DilateCost

/-! # Conditional splitting for maximal and independent sum entropy -/

noncomputable section
namespace Projections.Dilate.Split
open Projections.Dilate.Dist
variable {G F : Type} [AddCommGroup G] [AddCommGroup F] {m : Bool}

private theorem approx (m : Bool) (P Q : Dist F) {ε : ℝ} (he : 0 < ε) :
    ∃ K : Dist (F × F), Joins m P Q K ∧ D m P Q ≤ K.out.H - M P Q + ε := by
  by_contra! h
  have hz : D m P Q ≤ D m P Q - ε := by
    apply D_le
    intro K hk
    linarith only [h K hk]
  linarith

/-- Splitting off the coarse coordinate costs its actual entropy gain plus
the expected optimal gain on the free coordinates. The two suprema need not
be attained. -/
theorem conditional {P Q : Dist (G × F)} {W : Dist (G × G)}
    (hW : Joins m (P.map Prod.fst) (Q.map Prod.fst) W) :
    W.out.H - M (P.map Prod.fst) (Q.map Prod.fst) +
      W.ev (fun z => D m (P.given z.1) (Q.given z.2)) ≤ D m P Q := by
  suffices ∀ ε : ℝ, 0 < ε →
      W.out.H - M (P.map Prod.fst) (Q.map Prod.fst) +
        W.ev (fun z => D m (P.given z.1) (Q.given z.2)) ≤ D m P Q + ε by
    exact le_of_forall_pos_le_add this
  intro ε he
  choose K hK hε using fun z : G × G => approx m (P.given z.1) (Q.given z.2) he
  have h₁ := le_D (joins_glue hW hK)
  have h₂ := glue_H W K
  have h₃ := ev_M hW
  have h₄ := W.ev_mono (fun z _ => hε z)
  unfold ev at *
  rw [W.raw.avg_add,W.raw.avg_sub,W.raw.avg_const] at h₄
  linarith

theorem observe_D (m : Bool) (P Q : Dist G) (L T : Dist F) (f : F →+ G) :
    D m (observe P L f) (observe Q T f) ≤ D m P Q + D m L T := by
  apply D_le
  intro W hW
  obtain ⟨U,V,hU,hV,he⟩ := unshear hW
  rw [observe_M]
  linarith only [he,le_D hU,le_D hV]

/-- An arbitrary coupling of the two linear observations can be used in the
maximal case. In the independent case this gives the corresponding inequality
with all costs computed on independent sums. -/
theorem project {P Q : Dist G} {L T : Dist F} {f : F →+ G} {W : Dist (G × G)}
    (hW : Joins m (P.cv (L.map f)) (Q.cv (T.map f)) W) :
    W.out.H - M (P.cv (L.map f)) (Q.cv (T.map f)) +
      W.ev (fun z => D m ((observe P L f).given z.1) ((observe Q T f).given z.2)) ≤
    D m P Q + D m L T := by
  rw [← observe_fst,← observe_fst] at hW ⊢
  exact (conditional hW).trans (observe_D _ _ _ _ _ _)

end Projections.Dilate.Split
