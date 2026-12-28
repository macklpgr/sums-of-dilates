import Projections.DilatePivot
import Projections.DilateHad
import Projections.DilateBlock

namespace Projections.Dilate

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

/-! # Closing the extremal argument -/

theorem best_square {a b : ℤ} {k : ℕ} (hk : 4 ≤ k)
    (ha : a.natAbs < 2^(k*k)) (hb : b.natAbs < 2^(k*k)) :
    best true a b ≤ (k:ℝ)^2 + 471*k + 1 := by
  by_contra! hc
  have hc₁ : 1 ≤ best true a b := by nlinarith
  have hc₂ : (k:ℝ)^2 ≤ best true a b := by linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨F,i,P,Q,h⟩ := near_exists (by norm_num) hc₁
  have h' := h.maximal (by linarith)
  have h₁ := h'.square hk hc₂ ha hb
  have h₂ := h'.square hk hc₂ hb ha
  have hz := h.opt
  unfold R at hz
  have e := mul_lt_mul_of_pos_right hc h.pos
  linarith only [e,h₁,h₂,hz]

theorem best_rect {a b : ℤ} {k l : ℕ} (hk : 10 ≤ k)
    (hl : l*k ≤ 2^k + k) (hl' : 2^k ≤ 2*(k*l))
    (ha : a.natAbs < 2^(k*l)) (hb : b.natAbs < 2^(k*l)) :
    best false a b ≤ 2*(k:ℝ)*l + 89*k + 1 := by
  by_contra! hc
  have hc₁ : 1 ≤ best false a b := by nlinarith
  have hc₂ : (2:ℝ)^k ≤ best false a b := by
    have e : (2:ℝ)^k ≤ 2*(k*l) := by exact_mod_cast hl'
    linarith [Nat.cast_nonneg (α := ℝ) k]
  let N : ℕ := 2^(6*k)
  let ε : ℝ := (4*N)⁻¹
  have hp : 1 ≤ (4:ℝ)*N := by
    have h : 0 < N := by unfold N; positivity
    exact_mod_cast (show 1 ≤ 4*N by omega)
  have he : 0 < ε := by unfold ε; exact inv_pos.mpr (by linarith)
  have he₁ : ε ≤ 1 := inv_le_one_of_one_le₀ hp
  obtain ⟨F,i,P,Q,h⟩ := near_exists he (he₁.trans hc₁)
  have hh : ε * (4*N) ≤ 1 := le_of_eq (inv_mul_cancel₀ (by linarith))
  have h' := h.independent (by linarith) he.le hh
  have h₁ := h'.bound89 hk hl hc₂ ha hb
  have h₂ := h'.bound89 hk hl hc₂ hb ha
  have hz := h.opt
  unfold R at hz
  have hd := h.pos
  rw [D_false] at hz hd
  have e := mul_lt_mul_of_pos_right hc hd
  have e' := mul_le_of_le_one_left hd.le he₁
  linarith only [e,e',h₁,h₂,hz]

theorem target (m : Bool) (a b : ℤ) (P Q : Dist G) :
    ((P.sc a).cv (Q.sc b)).H ≤ M P Q + (best m a b + 2)*D m P Q := by
  linarith only [target_swap a b P Q,best_spec m a b P Q,d_le_D m P Q]

theorem target_max {a b : ℤ} {k : ℕ} (hk : 4 ≤ k)
    (ha : a.natAbs < 2^(k*k)) (hb : b.natAbs < 2^(k*k)) (P Q : Dist G) :
    ((P.sc a).cv (Q.sc b)).H ≤ M P Q + ((k:ℝ)^2 + 471*k + 3)*D true P Q := by
  linarith only [target true a b P Q,
    mul_le_mul_of_nonneg_right (best_square hk ha hb) (D_nonneg true P Q)]

theorem target_ind {a b : ℤ} {k l : ℕ} (hk : 10 ≤ k)
    (hl : l*k ≤ 2^k + k) (hl' : 2^k ≤ 2*(k*l))
    (ha : a.natAbs < 2^(k*l)) (hb : b.natAbs < 2^(k*l)) (P Q : Dist G) :
    ((P.sc a).cv (Q.sc b)).H ≤ M P Q + (2*(k:ℝ)*l + 89*k + 3)*d P Q := by
  have h := target false a b P Q
  rw [D_false] at h
  linarith only [h,mul_le_mul_of_nonneg_right (best_rect hk hl hl' ha hb) (d_nonneg P Q)]

end
end Projections.Dilate

