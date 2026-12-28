import Projections.DilateBlockBudget

/-! # A square-root remainder for the maximal-coupling block estimate -/

namespace Projections.Dilate

open Projections.Dilate.Dist

variable {G : Type} [AddCommGroup G] {P Q : Dist G} {C : ℝ} {k : ℕ}

namespace Block

theorem prefix_bound (h : MaxControl P Q C) (hk : 4 ≤ k) (hc : (k:ℝ)^2 ≤ C)
    {j : ℕ} (hj : j ≤ k) {e f : ℤ} (he : e.natAbs < 2^j) (hf : f.natAbs < 2^j) :
    (k:ℝ)*((carrier P Q (2*k) j e f).H - (Z P Q (2*k)).H) ≤
      (k*((j:ℝ)+23)+400*j)*D true P Q := by
  induction j generalizing e f with
  | zero =>
    rw [pow_zero] at he hf
    have he0 : e = 0 := by omega
    have hf0 : f = 0 := by omega
    rw [he0,hf0,carrier_zero,Nat.cast_zero,mul_zero,zero_add,add_zero]
    linarith only [noise_start h hk hc]
  | succ j ih =>
    obtain ⟨u,e',hu,he',rfl⟩ := split_digit (by norm_num : 1 ≤ 2) he
    obtain ⟨v,f',hv,hf',rfl⟩ := split_digit (by norm_num : 1 ≤ 2) hf
    have hz := h.init (2*k) (by omega)
    have hs := h.step (2*k) j e' f' (by omega)
    rw [Nat.cast_mul,Nat.cast_ofNat] at hz hs
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    exact advance (by exact_mod_cast hk) hc
      (by exact_mod_cast (show j ≤ k by omega)) (D_nonneg true P Q)
      (m := M P Q) (by linarith only [hz]) (ih (by omega) he' hf')
      (s := D true (carrier P Q (2*k) j e' f') (carrier P Q (2*k) j e' f'))
      (by linarith only [hs]) (noise_step h hk hc) (carrier_step P Q (2*k) j e' f' hu hv)

theorem digit_bound (h : MaxControl P Q C) (hk : 4 ≤ k) (hc : (k:ℝ)^2 ≤ C)
    (e f : ℤ) (he : e.natAbs < 2^k) (hf : f.natAbs < 2^k) :
    ((((Z P Q (2*k)).cv ((Z P Q (2*k)).sc (-(↑(2^k:ℕ):ℤ)))).cv
        (P.sc e)).cv (Q.sc f)).H ≤
      (Z P Q (2*k)).H + ((k:ℝ)+423)*D true P Q := by
  rw [Nat.cast_pow,Nat.cast_ofNat]
  apply le_trans (carrier_digit P Q (2*k) k e f)
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < k by positivity)).mp
  linarith only [prefix_bound h hk hc le_rfl he hf]

end Block

/-- With k blocks of k signed bits, the budget is k² plus 471k.
The group can have arbitrary torsion. -/
theorem MaxControl.square {P Q : Dist G} {C : ℝ} (h : MaxControl P Q C) {k : ℕ}
    (hk : 4 ≤ k) (hc : (k:ℝ)^2 ≤ C) {a b : ℤ}
    (ha : a.natAbs < 2^(k*k)) (hb : b.natAbs < 2^(k*k)) :
    ((P.sc a).cv (Q.sc b)).H ≤ M P Q + ((k:ℝ)^2+471*k)*D true P Q := by
  have hd := D_nonneg true P Q
  rw [pow_mul] at ha hb
  have h₁ := blocks P Q (Z P Q (2*k)) (show 1 ≤ (2:ℕ)^k from Nat.pow_pos (by omega)) ha hb
    (by positivity) (Block.digit_bound h hk hc)
  have h₂ := h.init (2*k) (by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat] at h₂
  linarith only [h₁,h₂]

theorem MaxControl.bound {P Q : Dist G} {C : ℝ} (h : MaxControl P Q C) {k : ℕ}
    (hk : 4 ≤ k) (hc : (k:ℝ)^2 ≤ C) {a b : ℤ}
    (ha : a.natAbs < 2^(k*k)) (hb : b.natAbs < 2^(k*k)) :
    ((P.sc a).cv (Q.sc b)).H ≤ M P Q + ((k:ℝ)^2+5000*k)*D true P Q := by
  apply le_trans (h.square hk hc ha hb)
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (by linarith only [Nat.cast_nonneg (α := ℝ) k]) (D_nonneg true P Q)) _

end Projections.Dilate
