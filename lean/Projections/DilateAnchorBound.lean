import Projections.DilateAnchor

namespace Projections.Dilate.Anchor

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

open Projections.Dilate.Dist Projections.Dilate.Many


theorem constant_terms (P Q : Dist G) (w : List ℤ) :
    Many.mix Q (w.map fun a => (a,P)) = roll P Q w ∧
    cost Q (w.map fun a => (a,P)) = w.length * d Q P := by
  induction w with
  | nil => simp [Many.mix,cost,fee,roll]
  | cons a w ih =>
    obtain ⟨he,hf⟩ := ih
    rw [List.map_cons,List.length_cons,Nat.cast_succ,Many.mix,roll,he]
    refine ⟨rfl,?_⟩
    change d Q P + cost Q _ = _
    rw [hf]
    ring

theorem basic_bound (m : Bool) (P Q : Dist G) {w : List ℤ} {r : ℕ} (hw : fits r w) :
    basic P Q w ≤ (C m w.length r+12*w.length)*D m P Q := by
  have hl : small r (w.map fun a => (a,P)) := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    exact hw t ht
  have h := C_spec m P Q (List.length_map _) hl
  obtain ⟨h₁,e₁⟩ := constant_terms P P w
  obtain ⟨h₂,e₂⟩ := constant_terms P Q w
  rw [value,price,gain,gain,h₁,h₂,e₁,e₂,d_comm Q] at h
  have hd := mul_le_mul_of_nonneg_left (self_d P Q) (Nat.cast_nonneg w.length : (0:ℝ) ≤ w.length)
  have ht := mul_le_mul_of_nonneg_left (d_le_D m P Q)
    (Nat.cast_nonneg w.length : (0:ℝ) ≤ w.length)
  unfold basic M
  linarith only [h,hd,ht]

theorem anchor_gain (m : Bool) (P : Dist G) {w : List ℤ} {r : ℕ} (hw : fits r w) :
    (roll P P w).H - P.H ≤ (C m w.length r+12*w.length)*D m P P := by
  have h := basic_bound m P P hw
  unfold basic M at h
  linarith

variable {m : Bool} {k r : ℕ} {ε : ℝ} {P Q : Dist G} {l : Terms G}

theorem Strong.fits (h : Strong m k r ε P Q l) : fits r (l.map Prod.fst) := by
  intro a ha
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  exact h.size z hz

theorem Strong.price_le (h : Strong m k r ε P Q l) (he : ε ≤ 1) (hk : 0 < k) :
    3 * price P Q l ≤ 13*k*D m P Q := by
  have h₁ := basic_bound m P Q h.fits
  have h₂ := basic_bound m Q P h.fits
  rw [List.length_map,h.len] at h₁
  rw [List.length_map,h.len,D_comm _ Q] at h₂
  have hh := mul_le_mul_of_nonneg_right (he.trans (show (1:ℝ) ≤ k by exact_mod_cast hk)) h.pos.le
  linarith only [h₁,h₂,hh,h.good,replace P Q l]

end
end Projections.Dilate.Anchor

