import Projections.DilateImplicit
import Projections.DilateNearAlgebra
import Projections.DilateTwoLaws

namespace Projections.Dilate.Anchor

open Real Projections.Dilate.Dist Projections.Dilate.Many
open scoped Classical
noncomputable section

variable {G : Type} [AddCommGroup G] {m : Bool} {k r : ℕ}
  {ε : ℝ} {P Q : Dist G} {l : Terms G}

/-- Multiply through by exp(−y) before using 1−y ≤ exp(−y).
This keeps the cost of the geometric envelope additive. -/
private theorem remove_envelope {L A : ℝ} (k v : ℕ) (ha : 0 ≤ A)
    (h : 0 < L → L ≤ 6 + A * envelope k L v) :
    L ≤ 6 + A + (41 + v) * k := by
  by_cases hc : 0 < L
  · let θ := (k:ℝ) / L
    let y := (41 + (v:ℝ)) * θ
    have hp : 0 ≤ θ := by unfold θ; positivity
    have he : envelope k L v ≤ exp y := by
      unfold y
      rw [add_mul, exp_add, exp_nat_mul]
      have hh : 1 + 41*θ ≤ exp (41*θ) := by rw [add_comm]; exact add_one_le_exp _
      exact mul_le_mul hh (pow_le_pow_left₀ (by positivity)
        (by rw [add_comm]; exact add_one_le_exp _) _) (by positivity) (exp_pos _).le
    have hu := (h hc).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left he ha))
    have hh := mul_le_mul_of_nonneg_right hu (exp_pos (-y)).le
    rw [add_mul, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one] at hh
    have hf : exp (-y) ≤ 1 := exp_le_one_iff.mpr (by unfold y; exact neg_nonpos.mpr (by positivity))
    have hy : L*y = (41 + v)*k := by unfold y θ; field_simp
    linarith only [hh,hf,hy,mul_le_mul_of_nonneg_left (add_one_le_exp (-y)) hc.le]
  · exact (le_of_not_gt hc).trans (by positivity)

def paperError (k r : ℕ) := 13 * √((k:ℝ)*r) + (75+3*(Nat.clog 2 k:ℝ))*k

def nearCost (k r : ℕ) (x : ℝ) :=
  36*k + (k:ℝ)*(Nat.clog 2 k:ℝ)/x + (3*(Nat.clog 2 k:ℝ)+18*r)*exp x

theorem constant_bound (m : Bool) (hk : 0 < k) (r : ℕ) :
    C m k r + 12*k ≤ coeff m*r + paperError k r := by
  obtain ⟨s,t,hr,h₁,h₂,h₃⟩ := blocksizes hk r
  let u := Nat.clog 2 k
  have hu : k ≤ 2^u := Nat.le_pow_clog (by decide : 1 < 2) k
  have hp := coeff_nn m
  have hh := remove_envelope k (bits u t+t)
    (show 0 ≤ (bits u t:ℝ) + s*(coeff m*(t+1)+2) by positivity)
    (implicit_bound m hk hu hr)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hc := mul_le_mul_of_nonneg_left h₁ hp
  have hd := mul_le_mul_of_nonneg_right (coeff_le m) (Nat.cast_nonneg t : (0:ℝ) ≤ t)
  have hs := mul_le_mul_of_nonneg_right (coeff_le m) (Nat.cast_nonneg s : (0:ℝ) ≤ s)
  have hu' := mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg u : (0:ℝ) ≤ u)
  have ht := mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg t : (0:ℝ) ≤ t)
  unfold bits u at hh
  unfold u at hu'
  unfold paperError
  push_cast at hh
  linarith only [hh,h₂,h₃,hk',hc,hd,hs,hu',ht,sqrt_nonneg ((k:ℝ)*r),
    Nat.cast_nonneg (Nat.clog 2 k) (α:=ℝ)]

theorem near_bound (hk : 0 < k) (hr : 0 < r) {x : ℝ} (hx : 0 < x) :
    C true k r + 12*k ≤ nearCost k r x := by
  apply near_algebra hk hr rfl hx
  intro hc
  let u := Nat.clog 2 k
  have h := implicit_bound true hk (Nat.le_pow_clog (by decide : 1 < 2) k)
    (show r ≤ 1*r by simp) hc
  rw [show bits (Nat.clog 2 k) 1 = u+3 by unfold bits u; omega,
    show u+3+1 = u+4 by omega, envelope, coeff, if_pos rfl] at h
  push_cast at h
  change C true k r ≤ 6 + ((u:ℝ)+3+4*r)*_
  linarith only [h]

/-- Theorem 4, with charges calculated from X−Y. The inputs of the sum
are independent. Each can have either of the two laws. -/
theorem two_laws (P Q : Dist G) {l : Terms G} {r : ℕ} (hk : 0 < l.length)
    (hr : 0 < r) (hs : small r l) (hl : ∀ z ∈ l, z.2 = P ∨ z.2 = Q) :
    let T := (Many.mix (point 0) l).H
    let E := paperError l.length r
    T ≤ M P Q + (r+E)*D true P (Q.sc (-1)) ∧
    T ≤ M P Q + (2*r+E)*d P (Q.sc (-1)) ∧
    ∀ x : ℝ, 0 < x → T ≤ M P Q + nearCost l.length r x * D true P (Q.sc (-1)) := by
  have cut (m : Bool) {a : ℝ} (h : C m l.length r + 12*l.length ≤ a) :=
    (mixed_bound m P Q hs hl).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (D_nonneg ..)))
  refine ⟨?_,?_,fun _ hx => cut true (near_bound hk hr hx)⟩
  · simpa only [coeff, if_true, one_mul] using cut true (constant_bound true hk r)
  · simpa only [coeff, Bool.false_eq_true, if_false, D_false] using cut false (constant_bound false hk r)

end
end Projections.Dilate.Anchor
