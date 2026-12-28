import Projections.DilateHadDigit
import Projections.DilateBlockDigits

/-! # A quantitative independent-noise block inequality -/
noncomputable section
namespace Projections.Dilate.Had
open Projections.Dilate.Dist ExactShin
open scoped Classical
variable {G : Type} [AddCommGroup G]

lemma sym_Z (P Q : Dist G) (n : ℕ) : (Z P Q n).sc (-1) = Z P Q n := by
  unfold Z noise
  rw [sc_rep,sc_cv,sc_sc,neg_mul_neg,one_mul,sc_one,cv_comm]

lemma blocks_nat (P Q : Dist G) (n k l : ℕ) {a b : ℤ}
    (ha : a.natAbs < (2^k)^l) (hb : b.natAbs < (2^k)^l) :
    let B := 2^k
    let W := Z P Q (n*B)
    ((P.sc a).cv (Q.sc b)).H ≤ W.H + l *
      (2*((Z P Q (n*B*(B+1))).H - W.H) + 2*B*((Z P Q (n+1)).H - (Z P Q n).H)) := by
  let B := 2^k
  let W := Z P Q (n*B)
  let U := 2*((Z P Q (n*B*(B+1))).H - W.H) + 2*B*((Z P Q (n+1)).H - (Z P Q n).H)
  have hs : (W.cv (W.sc (-(B:ℤ)))).H - W.H ≤
      2*((Z P Q (n*B*(B+1))).H - W.H) := by
    have h := hadamard W (sym_Z ..) k
    have e : W.rep (2^k+1) = Z P Q (n*B*(B+1)) := rep_times ..
    rw [e] at h
    simpa only [B,Nat.cast_pow,Nat.cast_ofNat] using h
  have hg (e f : ℤ) (he : e.natAbs < B) (hf : f.natAbs < B) :
      (((W.cv (W.sc (-(B:ℤ)))).cv (P.sc e)).cv (Q.sc f)).H ≤ W.H + U := by
    have hd := reserve_noise P Q n B e f he hf
    have h₁ : (Z P Q n).rep B = W := rep_times ..
    rw [h₁] at hd
    have h₂ := (gain_extra W (W.sc (-(B:ℤ))) ((P.sc e).cv (Q.sc f))).trans hd
    rw [cv_assoc _ (P.sc e)]
    unfold U
    unfold gain at h₂
    linarith only [hs,h₂]
  have h₃ := blocks_noise P Q W (B:=B) (ℓ:=l) (a:=a) (b:=b) (by unfold B; exact Nat.one_le_pow _ _ (by omega)) ha hb hg
  rw [cv_assoc] at h₃
  exact (H_cv_right ..).trans h₃

lemma packets (P Q : Dist G) (n k l : ℕ) {a b : ℤ}
    (ha : a.natAbs < (2^k)^l) (hb : b.natAbs < (2^k)^l) :
    let B := 2^k
    let W := Z P Q (n*B)
    R a b P Q ≤ W.H - M P Q + l *
      (2*((Z P Q (n*B*(B+1))).H - W.H) + 2*B*((Z P Q (n+1)).H - (Z P Q n).H)) := by
  have h₁ := blocks_nat P Q n k l ha hb
  have h₂ := blocks_nat P Q n k l hb ha
  unfold R
  dsimp only at h₁ h₂ ⊢
  linarith only [h₁,h₂]

end Projections.Dilate.Had
