import Projections.DilateIndLowerInject

/-! # Necessary leading constant two for the independent entropy inequality

The proof works at each finite scale, for every coprime signed pair.  No
asymptotic formula for the entropy of lattice sums is used.
-/
noncomputable section
namespace Projections.Dilate
open Real IndLower

theorem independent_forces_three {a b : ℤ} {H n N : ℕ} {C : ℝ}
    (hc : Nat.Coprime a.natAbs b.natAbs) (hH : max a.natAbs b.natAbs = H)
    (hN : 0 < N) (hNH : 2^(2*n)*N ≤ H)
    (hC : 0 ≤ C) (h : ∀ P : Dist ℤ, ((P.sc a).cv (P.sc b)).H ≤ P.H + C*d P P) :
    2*(n:ℝ)*Real.log N ≤ C*((n:ℝ)+3)*Real.log 2 := by
  let P := Dist.uniform (interval N) (interval_nonempty hN)
  have hs : P.raw.supp ⊆ interval N := Finset.Subset.refl _
  have hp : P.H = log N := by unfold P; rw [Dist.H_uniform,card_interval]
  have hl := dyadic_gain hc hH h P hs (2*n) hNH
  rw [Nat.cast_mul,Nat.cast_ofNat,hp] at hl
  rw [mul_assoc C]
  apply hl.trans
  apply mul_le_mul_of_nonneg_left _ hC
  linarith only [H_dyadic P hN hs n]

theorem independent_forces {a b : ℤ} {H n N : ℕ} {C : ℝ}
    (hc : Nat.Coprime a.natAbs b.natAbs) (hH : max a.natAbs b.natAbs = H)
    (hN : 0 < N) (hNH : 2^(2*n)*N ≤ H)
    (hC : 0 ≤ C) (h : ∀ P : Dist ℤ, ((P.sc a).cv (P.sc b)).H ≤ P.H + C*d P P) :
    2*(n:ℝ)*Real.log N ≤ C*((n:ℝ)+4)*Real.log 2 := by
  have hl := independent_forces_three hc hH hN hNH hC h
  have ht := mul_nonneg hC (log_nonneg (show (1:ℝ) ≤ 2 by norm_num))
  linarith only [hl,ht]

end Projections.Dilate
