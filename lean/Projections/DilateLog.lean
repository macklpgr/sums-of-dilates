import Projections.DilateBinary

namespace Projections.Dilate

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

/-! # Sharp leading-order bounds for two dilates, with explicit remainders -/

theorem independent_log {H : ℕ} (hH : 2^1024 ≤ H) {a b : ℤ}
    (ha : a.natAbs ≤ H) (hb : b.natAbs ≤ H) (P Q : Dist G) :
    ((P.sc a).cv (Q.sc b)).H ≤ M P Q +
      (2*(Real.log H/Real.log 2)+91*(Real.log (Real.log H/Real.log 2)/Real.log 2)+190)*d P Q := by
  have hh : (1024:ℝ) ≤ bin H := by exact_mod_cast bin_lb hH
  obtain ⟨n,hn,_,hl,hu⟩ := bits (show 1 ≤ H from le_trans (Nat.one_le_pow _ _ (by decide)) hH)
  have hn' : 2^10 ≤ n := by
    have h : (1024:ℝ) ≤ n := hh.trans hl.le
    exact_mod_cast (show 1024 ≤ n by exact_mod_cast h)
  obtain ⟨k,hk,hk',ht,hs⟩ := bits (show 1 ≤ n by omega)
  have hkn : 10 ≤ k := by exact_mod_cast (bin_lb hn').trans ht.le
  have e := independent_bits hkn hk.le hk' (ha.trans_lt hn) (hb.trans_lt hn) P Q
  apply e.trans
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (d_nonneg P Q))
  have hk₂ := bin_mono (show 0 < (n:ℝ) by linarith) (show (n:ℝ) ≤ 2 * bin H by linarith)
  rw [bin_double (by linarith)] at hk₂
  change 2*(n:ℝ) + 91*k + 3 ≤ 2*bin H + 91*bin (bin H) + 190
  linarith

theorem maximal_log {H : ℕ} (hH : 2^16 ≤ H) {a b : ℤ}
    (ha : a.natAbs ≤ H) (hb : b.natAbs ≤ H) (P Q : Dist G) :
    ((P.sc a).cv (Q.sc b)).H ≤ M P Q +
      (bin H + 473 * √(bin H) + 950)*D true P Q := by
  have hh : (16:ℝ) ≤ bin H := by exact_mod_cast bin_lb hH
  obtain ⟨n,hn,_,hl,hu⟩ := bits (show 1 ≤ H by omega)
  obtain ⟨k,hk,hk₁,hk₂,ht⟩ := root_bits (show 16 ≤ n by exact_mod_cast hh.trans hl.le)
  apply (maximal_bits hk hk₁ hk₂ (ha.trans_lt hn) (hb.trans_lt hn) P Q).trans
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (D_nonneg true P Q))
  have he : √(n:ℝ) ≤ √(bin H) + 1 := by
    rw [sqrt_le_iff]
    constructor
    · positivity
    nlinarith only [sq_sqrt (show 0 ≤ bin H by linarith),sqrt_nonneg (bin H),hu]
  linarith

/-- The exponent is measured against the doubling ratio for A+B. -/
theorem cardinality_log {H : ℕ} (hH : 2^16 ≤ H) {a b : ℤ}
    (ha : a.natAbs ≤ H) (hb : b.natAbs ≤ H)
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    log (dilates a b A B).card ≤ (log A.card + log B.card)/2 +
      (bin H + 473 * √(bin H) + 952) *
        (log (dilates 1 1 A B).card - (log A.card + log B.card)/2) := by
  have hh : (16:ℝ) ≤ bin H := by exact_mod_cast bin_lb hH
  have hp : 0 ≤ bin H + 473 * √(bin H) + 950 := by linarith [sqrt_nonneg (bin H)]
  have h := log_card_dilates hp (maximal_log hH hb ha) hA hB
  rw [show bin H + 473 * √(bin H) + 950 + 2 = bin H + 473 * √(bin H) + 952 by ring] at h
  exact h

end
end Projections.Dilate

