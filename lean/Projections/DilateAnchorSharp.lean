import Projections.DilateAnchorExplicit

namespace Projections.Dilate.Anchor

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

open Projections.Dilate.Dist Projections.Dilate.Many


open Projections.Dilate.Gibbs

theorem bound (m : Bool) (P : Dist G) (w : List ℤ) {r : ℕ} (hw : fits r w) :
    (roll P (point 0) w).H + w.length*D m P P ≤
    P.H+(coeff m*r+err w.length r)*D m P P := by
  have hn : (roll P (point 0) w).H ≤ (roll P P w).H := by
    simpa only [← roll_left,cv_zero] using H_cv_right P (roll P (point 0) w)
  cases w with
  | nil => simpa using hn.trans (all m P [] hw)
  | cons a w =>
    have he := mul_le_mul_of_nonneg_right
      (simplified m (show 0 < (a::w).length by simp) r) (D_nonneg m P P)
    linarith only [hn,anchor_gain m P hw,he]

theorem maximal (P : Dist G) (w : List ℤ) {r : ℕ} (hw : fits r w) :
    (roll P (point 0) w).H ≤ P.H+(r+err w.length r)*D true P P := by
  have hn : (roll P (point 0) w).H ≤ (roll P P w).H := by
    simpa only [← roll_left,cv_zero] using H_cv_right P (roll P (point 0) w)
  simpa only [coeff,if_true,one_mul] using hn.trans (all true P w hw)

theorem independent (P : Dist G) (w : List ℤ) {r : ℕ} (hw : fits r w) :
    (roll P (point 0) w).H ≤ P.H+(2*r+err w.length r)*d P P := by
  have hn : (roll P (point 0) w).H ≤ (roll P P w).H := by
    simpa only [← roll_left,cv_zero] using H_cv_right P (roll P (point 0) w)
  simpa only [coeff,Bool.false_eq_true,if_false,D_false] using hn.trans (all false P w hw)

/-- Many signed dilates of one finite set, with leading coefficient one
when the number k of terms satisfies k log(2k) = o(r). -/
theorem cardinality (w : List ℤ) {A : Finset G} (hA : A.Nonempty)
    {r : ℕ} (hw : fits r w) :
    ((sumset w A).card:ℝ) ≤ (A.card:ℝ) *
      ((dilates 1 1 A A).card / (A.card:ℝ)) ^ (r + err w.length r : ℝ) := by
  apply to_power w hA
  let P := Dist.uniform A hA
  have hd : D true P P ≤ spread A := by
    unfold spread
    linarith only [D_uniform hA hA]
  have hh : 0 ≤ (r:ℝ)+err w.length r-w.length := by
    unfold err
    have h := sqrt_nonneg ((w.length:ℝ)*r)
    nlinarith [Nat.cast_nonneg w.length (α:=ℝ),Nat.cast_nonneg r (α:=ℝ),
      Nat.cast_nonneg (Nat.clog 2 w.length) (α:=ℝ)]
  have hu := bound true P w hw
  rw [coeff,if_pos rfl,one_mul,show P.H = _ from H_uniform A hA] at hu
  have hb := log_size w hA
  change log (sumset w A).card ≤ (roll P (point 0) w).H + _ at hb
  linarith only [mul_le_mul_of_nonneg_left hd hh,hu,hb]

end
end Projections.Dilate.Anchor

