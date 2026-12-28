import Projections.DilateSplitProcessing

/-! # The sharper splitting inequality for independent sum entropy -/

noncomputable section
namespace Projections.Dilate
open Projections.Dilate.Dist ExactShin
variable {G F : Type} [AddCommGroup G] [AddCommGroup F]

namespace Split

/-- An independent coarse pair makes the mixture of the two conditional laws
a product. Only the information about the free inputs is charged. -/
theorem independent_loss (a b : ℤ) {P Q : Dist G} {L T : Dist F} {f : F →+ G}
    {W : Dist (G × G)} (hW : Joins false (P.cv (L.map f)) (Q.cv (T.map f)) W) :
    R a b L T ≤ W.ev (fun z =>
      R a b ((observe P L f).given z.1) ((observe Q T f).given z.2)) +
      (M (P.cv (L.map f)) (Q.cv (T.map f)) - M P Q) := by
  rw [← observe_fst,← observe_fst] at hW
  have h₁ := independent_orientation a b hW
  have h₂ := independent_orientation b a hW
  have h₃ := ev_M hW
  rw [observe_snd,observe_snd] at h₁ h₂
  rw [observe_M,observe_fst,observe_fst] at h₃
  simp only [R,M,ev,div_eq_inv_mul,FinProb.avg_mul,FinProb.avg_add,
    FinProb.avg_sub] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

end Split

theorem split_ind {a b : ℤ} {C : ℝ} (hc : 0 < C)
    (hC : ∀ (U V : Dist F), R a b U V ≤ C * D false U V)
    (P Q : Dist G) (L T : Dist F) (f : F →+ G) :
    C * D false (P.cv (L.map f)) (Q.cv (T.map f)) + R a b L T ≤
      C * (D false P Q + D false L T) +
        (M (P.cv (L.map f)) (Q.cv (T.map f)) - M P Q) := by
  rw [← le_sub_iff_add_le,← le_div_iff₀' hc]
  apply D_le
  intro W hW
  rw [le_div_iff₀' hc]
  have hd := mul_le_mul_of_nonneg_left (Split.project hW) hc.le
  have hl := Split.independent_loss a b hW
  have he := W.ev_mono (fun z _ =>
    hC ((Split.observe P L f).given z.1) ((Split.observe Q T f).given z.2))
  unfold ev at *
  rw [W.raw.avg_mul] at he
  linarith only [hd,hl,he]

theorem split_d {a b : ℤ} {C : ℝ} (hc : 0 < C)
    (hC : ∀ (U V : Dist F), R a b U V ≤ C * d U V)
    (P Q : Dist G) (L T : Dist F) (f : F →+ G) :
    C * d (P.cv (L.map f)) (Q.cv (T.map f)) + R a b L T ≤
      C * (d P Q + d L T) +
        (M (P.cv (L.map f)) (Q.cv (T.map f)) - M P Q) := by
  simpa only [D_false] using
    split_ind (a:=a) (b:=b) hc (fun U V => by rw [D_false]; exact hC U V) P Q L T f

end Projections.Dilate
