import Projections.DilateBlockCarrier

/-! # Scalar budget for the binary prefix recursion -/

namespace Projections.Dilate.Block

/-- Spend a bound in units of C using C at least the square of the block length. -/
theorem rescale {C k d p t : ℝ} (hk : 0 < k) (hc : k^2 ≤ C)
    (hd : 0 ≤ d) (hp : 0 ≤ p) (h : C*t ≤ p*k*d) : k*t ≤ p*d := by
  rcases le_total t 0 with ht | ht
  · exact (mul_nonpos_of_nonneg_of_nonpos hk.le ht).trans (mul_nonneg hp hd)
  apply (mul_le_mul_iff_right₀ hk).mp
  linarith only [mul_le_mul_of_nonneg_right hc ht, h]

/-- A uniform induction. Keep k times the excess of the observation over
the unscaled noise below (k(j+23)+400j)d up to j=k. -/
theorem advance {C k j d w v z m s t : ℝ}
    (hk : 4 ≤ k) (hc : k^2 ≤ C) (hj : j ≤ k) (hd : 0 ≤ d)
    (hz : z - m ≤ 48*k*d)
    (hw : k*(w-z) ≤ (k*(j+23)+400*j)*d)
    (hs : C*(s-d) ≤ 128*k*d + (w-m))
    (ht : k*t ≤ 24*d)
    (hv : v ≤ w + s + t) :
    k*(v-z) ≤ (k*(j+1+23)+400*(j+1))*d := by
  have hk' : 0 < k := by linarith only [hk]
  have hcost : w-m ≤ 160*k*d := by
    apply (mul_le_mul_iff_right₀ hk').mp
    have hpoly : k*(j+23)+400*j ≤ 112*k*k := by
      linarith only [hj, mul_le_mul_of_nonneg_left hj hk'.le,
        mul_le_mul_of_nonneg_right hk hk'.le,hk]
    linarith only [mul_le_mul_of_nonneg_left hz hk'.le, hw,
      mul_le_mul_of_nonneg_right hpoly hd]
  have hs' : k*(s-d) ≤ 288*d :=
    rescale hk' hc hd (by norm_num) (by linarith only [hs,hcost])
  linarith only [hw,hs',ht,hd,mul_le_mul_of_nonneg_left hv hk'.le]

variable {G : Type} [AddCommGroup G] {P Q : Dist G} {C : ℝ} {k : ℕ}

/-- The entropy cost of the two extra units of noise at a binary digit. -/
theorem noise_step (h : MaxControl P Q C) (hk : 4 ≤ k) (hc : (k:ℝ)^2 ≤ C) :
    (k:ℝ) * ((Z P Q (2*k+2)).H - (Z P Q (2*k)).H) ≤ 24*D true P Q := by
  have hk4 : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0:ℝ) < k := by linarith only [hk4]
  have hd := D_nonneg true P Q
  have h₁ := rescale hkp hc hd (by norm_num : (0:ℝ) ≤ 44)
    (h.grow k (by omega))
  have h₂ : (Z P Q (2*k)).H - (Z P Q k).H ≤ 12*D true P Q := by
    apply (mul_le_mul_iff_right₀ hkp).mp
    linarith only [h₁,mul_le_mul_of_nonneg_right hk4 hd]
  have h₃ := Z_inc P Q k 2
  rw [Nat.cast_ofNat] at h₃
  linarith only [h₂,h₃]

theorem noise_start (h : MaxControl P Q C) (hk : 4 ≤ k) (hc : (k:ℝ)^2 ≤ C) :
    (k:ℝ) * ((Z P Q (2*(2*k))).H - (Z P Q (2*k)).H) ≤ 23*k*D true P Q := by
  have hk4 : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0:ℝ) < k := by linarith only [hk4]
  have hd := D_nonneg true P Q
  have hg := h.grow (2*k) (by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat] at hg
  have h₁ := rescale hkp hc hd (by norm_num : (0:ℝ) ≤ 88)
    (t := (Z P Q (2*(2*k))).H - (Z P Q (2*k)).H - D true P Q)
    (by linarith only [hg])
  linarith only [h₁,mul_le_mul_of_nonneg_right hk4 hd]

end Projections.Dilate.Block
