import Projections.DilateBlockStep
import Projections.DilateConv

/-! # Signed block decomposition for two integer coefficients -/

namespace Projections.Dilate

open Projections.Dilate.Dist

variable {G : Type} [AddCommGroup G]

/-- A one-block cost applies independently at every base-B step even though
the digits are all evaluated on the very same input. This variant retains
an independent copy of the noise on the final output. -/
theorem blocks_noise (P Q N : Dist G) {B ℓ : ℕ} {a b : ℤ} {U : ℝ}
    (hB : 1 ≤ B) (ha : a.natAbs < B^ℓ) (hb : b.natAbs < B^ℓ)
    (hd : ∀ e f : ℤ, e.natAbs < B → f.natAbs < B →
      (((N.cv (N.sc (-(B:ℤ)))).cv (P.sc e)).cv (Q.sc f)).H ≤ N.H + U) :
    ((N.cv (P.sc a)).cv (Q.sc b)).H ≤ N.H + ℓ*U := by
  induction ℓ generalizing a b with
  | zero =>
    rw [pow_zero] at ha hb
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    rw [ha0,hb0,sc_zero,sc_zero,cv_zero,cv_zero,Nat.cast_zero,zero_mul,add_zero]
  | succ l ih =>
    obtain ⟨e,a',he,ha',rfl⟩ := split_digit hB ha
    obtain ⟨f,b',hf,hb',rfl⟩ := split_digit hB hb
    have step := block_step P Q N e f a' b' B
    rw [cv_right_comm _ _ (N.sc (-(B:ℤ))), cv_right_comm N _ (N.sc (-(B:ℤ))),
      cv_comm _ N, ← cv_assoc N (P.sc a') (Q.sc b')] at step
    rw [Nat.cast_succ,add_mul,one_mul]
    linarith only [step, ih ha' hb', hd e f he hf]

/-- A uniform entropy bound for one block gives the full integer bound. -/
theorem blocks (P Q N : Dist G) {B ℓ : ℕ} {a b : ℤ} {U : ℝ}
    (hB : 1 ≤ B) (ha : a.natAbs < B^ℓ) (hb : b.natAbs < B^ℓ)
    (_hU : 0 ≤ U)
    (hd : ∀ e f : ℤ, e.natAbs < B → f.natAbs < B →
      (((N.cv (N.sc (-(B:ℤ)))).cv (P.sc e)).cv (Q.sc f)).H ≤ N.H + U) :
    ((P.sc a).cv (Q.sc b)).H ≤ N.H + ℓ*U := by
  have h := blocks_noise P Q N hB ha hb hd
  rw [cv_assoc] at h
  exact le_trans (H_cv_right _ _) h

end Projections.Dilate
