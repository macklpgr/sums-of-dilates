import Projections.DilateAnchorEnd

namespace Projections.Dilate.Anchor

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

open Projections.Dilate.Dist Projections.Dilate.Many


theorem amortize {x b A f d : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ b) (ha : 0 ≤ A) (hd : 0 ≤ d)
    (h : b * f ≤ (b + A)*d) : x*f ≤ (x+A)*d := by
  rcases le_total d f with h₁|h₁
  · have e := mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr h₁)
    linarith only [h,e]
  · linarith only [mul_le_mul_of_nonneg_left h₁ hx0,mul_nonneg ha hd]

def overhead (k u s t : ℕ) := toll k (bits u t) + 12+2*(bits u t:ℝ)+380*s

theorem C_bound (m : Bool) {k u s t r : ℕ} (hk : 0 < k) (hu : k ≤ 2^u) (hr : r ≤ t*s) :
    C m k r ≤ rate m s t + overhead k u s t := by
  let j := bits u t
  let ε := 1/(4*(2:ℝ)^j)
  have hp : 0 < ε := by unfold ε; positivity
  have he : ε ≤ 1 := by
    rw [show ε = 1/(4*(2:ℝ)^j) by rfl,div_le_iff₀ (by positivity : 0 < 4*(2:ℝ)^j)]
    linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=j)]
  have ht : 4*(2:ℝ)^j*ε ≤ 1 := by dsimp [ε]; field_simp; exact le_rfl
  have ha := toll_nn k j
  have hh : 0 ≤ rate m s t := by
    have hn := coeff_nn m
    unfold rate
    positivity
  by_contra! h
  unfold overhead at h
  change rate m s t + (toll k j + 12 + 2*j + 380*s) < C m k r at h
  have hs : 0 ≤ (s:ℝ) := Nat.cast_nonneg _
  have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  have hc : 0 < C m k r := by linarith
  have hz : toll k (bits u t) ≤ C m k r := by change toll k j ≤ _; linarith
  obtain ⟨E,i,P,Q,l,hn⟩ := choose_pair hp (show ε ≤ C m k r by linarith)
  obtain ⟨hg,hd,hd'⟩ := hn.level hk hp hc j ht hz
  have hu₁ := hn.end_bound hk hp hc hu ht hz hr
  have hu₂ := amortize (x:=rate m s t) hh (by linarith) ha hn.pos.le hd
  have hu₃ := mul_le_mul_of_nonneg_left hd' hs
  have he' := mul_le_mul_of_nonneg_right he hn.pos.le
  have hh' := mul_lt_mul_of_pos_right h hn.pos
  unfold rate at hu₂ hh'
  unfold j at hu₂ hu₃ hg hh'
  dsimp only at hu₁
  linarith only [hu₁,hu₂,hu₃,hg,hh',he']

end
end Projections.Dilate.Anchor

