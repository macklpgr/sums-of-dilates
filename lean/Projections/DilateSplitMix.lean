import Projections.DilateSplitProject

/-! # Averaging the cost of replacing a marginal by a conditional sample -/

noncomputable section
namespace Projections.Dilate.Split
open Projections.Dilate.Dist
variable {G F : Type} [AddCommGroup F]

/-- Averaging the independent differences against all conditional laws gives
the difference against a fresh unconditional sample. -/
theorem difference_mix (P : Dist (G × F)) (X : Dist F) :
    (P.map Prod.fst).bind (fun a => X.cv ((P.given a).sc (-1))) =
      X.cv ((P.map Prod.snd).sc (-1)) := by
  ext t
  rw [ev_bind,ev_cv,← P.bind_given]
  simp only [ev_cv,ev_sc,ev_bind]
  exact ev_swap (P.map Prod.fst) X
    (fun a x => (P.given a).ev (fun y => t (x+(-1:ℤ) • y)))

theorem difference_H (P : Dist (G × F)) (X : Dist F) :
    (P.map Prod.fst).ev (fun a => (X.cv ((P.given a).sc (-1))).H) ≤
      (X.cv ((P.map Prod.snd).sc (-1))).H := by
  rw [← difference_mix P X]
  exact H_mix _ _

/-- The averaging argument only needs the one-variable replacement inequality.
In particular the two conditioning observations may be correlated. -/
theorem average {m : Bool} {P Q : Dist (G × F)} {W : Dist (G × G)}
    (hW : Joins m (P.map Prod.fst) (Q.map Prod.fst) W)
    (r : Dist F → Dist F → ℝ)
    (hr : ∀ X Y U V : Dist F, r X Y + M X Y + M U V ≤
      r U V + (X.cv (U.sc (-1))).H + (Y.cv (V.sc (-1))).H) :
    r (P.map Prod.snd) (Q.map Prod.snd) + M (P.map Prod.snd) (Q.map Prod.snd) +
        (M P Q - M (P.map Prod.fst) (Q.map Prod.fst)) ≤
      W.ev (fun z => r (P.given z.1) (Q.given z.2)) +
        ((P.map Prod.snd).cv ((P.map Prod.snd).sc (-1))).H +
        ((Q.map Prod.snd).cv ((Q.map Prod.snd).sc (-1))).H := by
  have h₁ := difference_H P (P.map Prod.snd)
  have h₂ := difference_H Q (Q.map Prod.snd)
  rw [← hW.left,ev_map] at h₁
  rw [← hW.right,ev_map] at h₂
  have h₃ := ev_M hW
  have h₄ := W.ev_mono (fun z _ => hr (P.map Prod.snd) (Q.map Prod.snd)
    (P.given z.1) (Q.given z.2))
  unfold ev at *
  rw [W.raw.avg_add,W.raw.avg_const,W.raw.avg_add,W.raw.avg_add] at h₄
  linarith

variable [AddCommGroup G]

theorem loss {m : Bool} {P Q : Dist G} {L T : Dist F} {f : F →+ G}
    {W : Dist (G × G)} (hW : Joins m (P.cv (L.map f)) (Q.cv (T.map f)) W)
    (r : Dist F → Dist F → ℝ)
    (hr : ∀ X Y U V : Dist F, r X Y + M X Y + M U V ≤
      r U V + (X.cv (U.sc (-1))).H + (Y.cv (V.sc (-1))).H) :
    r L T ≤
      W.ev (fun z => r ((observe P L f).given z.1) ((observe Q T f).given z.2)) +
        self L + self T + (M (P.cv (L.map f)) (Q.cv (T.map f)) - M P Q) := by
  rw [← observe_fst,← observe_fst] at hW
  have h := average hW r hr
  rw [observe_snd,observe_snd,observe_M,observe_fst,observe_fst] at h
  unfold self M at *
  linarith

theorem combine {m : Bool} {C : ℝ} (hc : 0 < C)
    (r : Dist F → Dist F → ℝ)
    (hr : ∀ X Y U V : Dist F, r X Y + M X Y + M U V ≤
      r U V + (X.cv (U.sc (-1))).H + (Y.cv (V.sc (-1))).H)
    (hC : ∀ U V : Dist F, r U V ≤ C * D m U V)
    (P Q : Dist G) (L T : Dist F) (f : F →+ G) :
    C * D m (P.cv (L.map f)) (Q.cv (T.map f)) + r L T ≤
      C * (D m P Q + D m L T) + self L + self T +
      (M (P.cv (L.map f)) (Q.cv (T.map f)) - M P Q) := by
  rw [← le_sub_iff_add_le,← le_div_iff₀' hc]
  apply D_le
  intro W hW
  rw [le_div_iff₀' hc]
  have hd := mul_le_mul_of_nonneg_left (project hW) hc.le
  have hl := loss hW r hr
  have he := W.ev_mono (fun z _ =>
    hC ((observe P L f).given z.1) ((observe Q T f).given z.2))
  unfold ev at *
  rw [W.raw.avg_mul] at he
  linarith only [hd,hl,he]

end Projections.Dilate.Split
