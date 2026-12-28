import Projections.DilateOptimal
import Projections.DilateSets

namespace Projections.Dilate

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

/-! # Bounds in terms of bit length -/

theorem independent_bits {a b : ℤ} {n k : ℕ} (hk : 10 ≤ k) (hn : n ≤ 2^k)
    (hk' : 2^k ≤ 2*n) (ha : a.natAbs < 2^n) (hb : b.natAbs < 2^n) (P Q : Dist G) :
    ((P.sc a).cv (Q.sc b)).H ≤ M P Q + (2*(n:ℝ) + 91*k + 3)*d P Q := by
  let l := n/k+1
  have hl : l*k ≤ 2^k + k := by
    rw [show l*k = n/k*k + k by unfold l; ring]
    exact Nat.add_le_add_right ((Nat.div_mul_le_self n k).trans hn) k
  have hl' : k*l ≤ n + k := by
    rw [show k*l = n/k*k + k by unfold l; ring]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have he : n ≤ k*l := by
    have hm := Nat.mod_lt n (show 0 < k by omega)
    rw [show k*l = k*(n/k) + k by unfold l; ring]
    have h := Nat.mod_add_div n k
    omega
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) he
  have h := target_ind hk hl (hk'.trans (Nat.mul_le_mul_left _ he))
    (ha.trans_le hp) (hb.trans_le hp) P Q
  apply h.trans
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (d_nonneg P Q))
  have e : (k:ℝ)*l ≤ n+k := by exact_mod_cast hl'
  linarith

theorem maximal_bits {a b : ℤ} {n k : ℕ} (hk : 4 ≤ k) (hn : n ≤ k*k)
    (hk' : k*k ≤ n + 2*k) (ha : a.natAbs < 2^n) (hb : b.natAbs < 2^n) (P Q : Dist G) :
    ((P.sc a).cv (Q.sc b)).H ≤ M P Q + ((n:ℝ) + 473*k + 3)*D true P Q := by
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  apply (target_max hk (ha.trans_le hp) (hb.trans_le hp) P Q).trans
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (D_nonneg true P Q))
  have e : (k:ℝ)*k ≤ n+2*k := by exact_mod_cast hk'
  linarith

theorem cardinality_bits {a b : ℤ} {n k : ℕ} (hk : 4 ≤ k) (hn : n ≤ k*k)
    (hk' : k*k ≤ n + 2*k) (ha : a.natAbs < 2^n) (hb : b.natAbs < 2^n)
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    log (dilates a b A B).card ≤ (log A.card + log B.card)/2 +
      ((n:ℝ) + 473*k + 5) * (log (dilates 1 1 A B).card - (log A.card + log B.card)/2) := by
  have h := log_card_dilates (show 0 ≤ (n:ℝ) + 473*k + 3 by positivity) (maximal_bits hk hn hk' hb ha) hA hB
  rw [show (n:ℝ) + 473*k + 3 + 2 = n + 473*k + 5 by ring] at h
  exact h

end
end Projections.Dilate

