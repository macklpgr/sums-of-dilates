import Projections.DilateManyBinary

namespace Projections.Dilate.Many

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

open Projections.Dilate.Dist


theorem input_upper (Q : Dist G) {r m : ℕ} {l : Terms G} (hl : small r l)
    (hm : l.length ≤ m) (hp : 0 < m) :
    gain Q l ≤ (Z Q Q m).H-Q.H + 7*r*d (Z Q Q m) (Z Q Q m) + 3*cost Q l := by
  have hh : fits r (l.map Prod.fst) := by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    exact hl z hz
  have hr := roll_bound Q hh (by rwa [List.length_map] : (l.map Prod.fst).length ≤ m)
  have hf : ∃ R : Dist G, Z Q Q m = R.cv Q := by
    obtain ⟨V,hV⟩ := cover (w:=[1]) Q
      (fits_cons.mpr ⟨by decide,by simp [fits]⟩) hp
    rw [roll,roll,sc_one,cv_zero,cv_comm] at hV
    exact ⟨V,hV⟩
  have ht : (roll Q Q (l.map Prod.fst)).H ≤ (roll Q (Z Q Q m) (l.map Prod.fst)).H := by
    obtain ⟨R,hR⟩ := hf
    rw [hR,roll_left]
    exact H_cv_right _ _
  dsimp only at hr
  unfold gain
  linarith only [hr,ht,replace Q Q l]

def level (k : ℕ) (Q : Dist G) (m : ℕ) := (k:ℝ) * ((Z Q Q m).H - Q.H)
def inc (k : ℕ) (Q : Dist G) (m : ℕ) := (k:ℝ) * d (Z Q Q m) (Z Q Q m)
def factor (x : ℝ) := 3/(x-2)

theorem step (k : ℕ) (Q : Dist G) (m : ℕ) :
    level k Q (2*m) = level k Q m + inc k Q m := by
  rw [level,level,inc,two_mul,Z_add,d,M]
  ring

theorem level_first (Q : Dist G) (l : Terms G) : level l.length Q 1 ≤ 33*cost Q l := by
  have h := init_noise Q Q 1
  rw [M,Nat.cast_one] at h
  unfold level
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg l.length : (0:ℝ) ≤ l.length),
    cost_self Q l]

variable {k r : ℕ} {Q : Dist G} {l : Terms G} {ε : ℝ}

theorem Near.increment (h : Near k r ε Q l) (hc : 40 ≤ opt k r)
    (he : 0 ≤ ε) {m : ℕ} (hm : 0 < m) (ht : 4*m*ε ≤ 1) :
    inc k Q m ≤ factor (opt k r) * ((opt k r+3)*cost Q l + level k Q m) := by
  obtain ⟨F,i,n,s,hn,hs⟩ := Copies.exists_noise Q m hm
  have hd := s.split h (by linarith)
  rw [hs] at hd
  have hn' : (n:ℝ) ≤ 4*m := by exact_mod_cast (show n ≤ 4*m by omega)
  have hg := (mul_le_mul_of_nonneg_right hn' he).trans ht
  unfold inc level factor
  rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < opt k r-2)]
  linarith only [hd,mul_le_mul_of_nonneg_right hg h.pos.le]

end
end Projections.Dilate.Many

