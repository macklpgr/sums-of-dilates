import Projections.DilateAnchorC

namespace Projections.Dilate.Anchor

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

open Projections.Dilate.Dist Projections.Dilate.Many


def err (k r : ℕ) := (500+4*(Nat.clog 2 k:ℝ))*k + 400*√((k:ℝ)*r)

theorem err_nn (k r : ℕ) : 0 ≤ err k r := by unfold err; positivity

theorem blocksizes {k : ℕ} (hk : 0 < k) (r : ℕ) :
    ∃ s t : ℕ, r ≤ t*s ∧
      (t:ℝ)*s ≤ r+t ∧ (t:ℝ)*k ≤ √((k:ℝ)*r)+k ∧ (s:ℝ) ≤ √((k:ℝ)*r)+1 := by
  let y := √((k:ℝ)*r)
  let t := ⌊y/k⌋₊+1
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hy : 0 ≤ y := sqrt_nonneg _
  have ht : 0 < t := Nat.succ_pos _
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have h₁ : y < t*k := by
    apply (div_lt_iff₀ hk').mp
    dsimp [t]; rw [Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have h₂ : (t:ℝ)*k ≤ y+k := by
    dsimp [t]
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add ((le_div_iff₀ hk').mp (Nat.floor_le (div_nonneg hy hk'.le))) le_rfl
  have h₃ : (r:ℝ) ≤ t*y := by
    have he := mul_le_mul_of_nonneg_right h₁.le hy
    have hs : y*y = k*r := by rw [← sq]; exact sq_sqrt (by positivity)
    apply le_of_mul_le_mul_left _ hk'
    linarith only [he,hs]
  have hd : (t:ℝ)*(r/t:ℕ) ≤ r := by exact_mod_cast Nat.mul_div_le r t
  have h₄ : ((r/t:ℕ):ℝ) ≤ y := le_of_mul_le_mul_left (hd.trans h₃) ht'
  refine ⟨r/t+1,t,?_,?_,h₂,?_⟩
  · rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm t]
    exact (Nat.lt_div_mul_add ht).le
  · push_cast; linarith only [hd]
  · push_cast; exact add_le_add h₄ le_rfl

theorem coeff_le (m : Bool) : coeff m ≤ 2 := by cases m <;> norm_num [coeff]

theorem simplified (m : Bool) {k : ℕ} (hk : 0 < k) (r : ℕ) :
    C m k r + 13*k ≤ coeff m*r + err k r := by
  obtain ⟨s,t,hr,h₁,h₂,h₃⟩ := blocksizes hk r
  let u := Nat.clog 2 k
  have hh := C_bound m hk (Nat.le_pow_clog (by decide : 1 < 2) k) hr
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hc := mul_le_mul_of_nonneg_left h₁ (coeff_nn m)
  have hd := mul_le_mul_of_nonneg_right (coeff_le m) (Nat.cast_nonneg t : (0:ℝ) ≤ t)
  have hu := mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg u : (0:ℝ) ≤ u)
  have ht := mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg t : (0:ℝ) ≤ t)
  unfold rate overhead toll bits at hh
  unfold err
  push_cast at hh
  unfold u at hu
  linarith only [hh,h₂,h₃,hk',hc,hd,hu,ht,sqrt_nonneg ((k:ℝ)*r)]

theorem all (m : Bool) (P : Dist G) (w : List ℤ) {r : ℕ} (hw : fits r w) :
    (roll P P w).H ≤ P.H+(coeff m*r+err w.length r)*D m P P := by
  cases w with
  | nil =>
    have h := coeff_nn m
    exact le_add_of_nonneg_right (mul_nonneg (add_nonneg (by positivity) (err_nn _ _)) (D_nonneg ..))
  | cons a w =>
    have h := simplified m (show 0 < (a::w).length by simp) r
    have hh := mul_le_mul_of_nonneg_right
      (show C m (a::w).length r + 12*(a::w).length ≤ coeff m*r + err (a::w).length r by
        linarith only [h,Nat.cast_nonneg (a::w).length (α:=ℝ)]) (D_nonneg m P P)
    linarith only [anchor_gain m P hw,hh]

end
end Projections.Dilate.Anchor

