import Projections.DilateSplitMix
import Projections.DilateChannel

/-!
# The projection inequality for an independent pivot and a free vector

The free vector may have arbitrary dimension. The same argument applies when
the sum capacity is an independent entropy and when it is the supremum over
all couplings. The conditional target test always uses independent samples.
-/

noncomputable section
namespace Projections.Dilate
open Projections.Dilate.Dist
variable {G F : Type} [AddCommGroup G] [AddCommGroup F]

namespace Split

private theorem one_orientation (a b : ℤ) (X Y U V : Dist F) :
    ((X.sc a).cv (Y.sc b)).H ≤ ((U.sc a).cv (V.sc b)).H +
      (X.cv (U.sc (-1))).H - U.H + (Y.cv (V.sc (-1))).H - V.H := by
  have h := channel Y V (U.sc a) b
  rw [cv_comm (Y.sc b),cv_comm (V.sc b)] at h
  linarith only [h,channel X U (Y.sc b) a]

theorem replace (a b : ℤ) (X Y U V : Dist F) :
    R a b X Y + M X Y + M U V ≤ R a b U V +
      (X.cv (U.sc (-1))).H + (Y.cv (V.sc (-1))).H := by
  unfold R M
  linarith only [one_orientation a b X Y U V,one_orientation b a X Y U V]

/-- Averaged loss for the symmetric target test after both conditional
replacements, for any admissible coupling of the linear observations. -/
theorem mixed {m : Bool} (a b : ℤ) {P Q : Dist G} {L T : Dist F} {f : F →+ G}
    {W : Dist (G × G)} (hW : Joins m (P.cv (L.map f)) (Q.cv (T.map f)) W) :
    R a b L T ≤ W.ev (fun z =>
      R a b ((observe P L f).given z.1) ((observe Q T f).given z.2)) +
      self L + self T + (M (P.cv (L.map f)) (Q.cv (T.map f)) - M P Q) :=
  loss hW (R a b) (replace a b)

end Split

theorem split {m : Bool} {a b : ℤ} {C : ℝ} (hc : 0 < C)
    (hC : ∀ (U V : Dist F), R a b U V ≤ C * D m U V)
    (P Q : Dist G) (L T : Dist F) (f : F →+ G) :
    C * D m (P.cv (L.map f)) (Q.cv (T.map f)) + R a b L T ≤
      C * (D m P Q + D m L T) + self L + self T +
        (M (P.cv (L.map f)) (Q.cv (T.map f)) - M P Q) :=
  Split.combine hc (R a b) (Split.replace a b) hC P Q L T f

end Projections.Dilate
