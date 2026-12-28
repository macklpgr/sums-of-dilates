import Projections.DilateAnchorRadix

namespace Projections.Dilate.Anchor

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

open Projections.Dilate.Dist Projections.Dilate.Many


def toll (k j : ℕ) := (47+2*(j:ℝ))*k
theorem toll_nn (k j : ℕ) : 0 ≤ toll k j := by unfold toll; positivity

variable {m : Bool} {k r : ℕ} {ε : ℝ} {P Q : Dist G} {l : Terms G}


theorem Strong.level (h : Strong m k r ε P Q l) (hk : 0 < k) (he : 0 < ε)
    (hc : 0 < C m k r) (j : ℕ) (ht : 4*(2:ℝ)^j*ε ≤ 1) (hj : toll k j ≤ C m k r) :
    let N := Z P Q (2^j)
    N.H-M P Q ≤ (11+2*j)*D m P Q ∧
    C m k r * D m N N ≤ (C m k r + toll k j)*D m P Q ∧ D m N N ≤ 2*D m P Q := by
  have aux (b : ℕ) (hb : 4*(2:ℝ)^b*ε ≤ 1) (hp : toll k b ≤ C m k r)
      (hh : (Z P Q (2^b)).H-M P Q ≤ (11+2*b)*D m P Q) :
      C m k r * D m (Z P Q (2^b)) (Z P Q (2^b)) ≤ (C m k r+toll k b)*D m P Q ∧
      D m (Z P Q (2^b)) (Z P Q (2^b)) ≤ 2*D m P Q := by
    have hd := h.bound hk he hc (by positivity : 0 < 2^b) (by push_cast; exact hb)
    have hh' := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    have hy : C m k r * D m (Z P Q (2^b)) (Z P Q (2^b)) ≤ (C m k r+toll k b)*D m P Q := by
      unfold toll
      linarith only [hd,hh']
    refine ⟨hy,?_⟩
    apply le_of_mul_le_mul_left _ hc
    linarith only [hy,mul_le_mul_of_nonneg_right hp h.pos.le]
  dsimp only
  suffices h1 : (Z P Q (2^j)).H-M P Q ≤ (11+2*j)*D m P Q from ⟨h1,aux _ ht hj h1⟩
  induction j with
  | zero =>
    have h₁ := init_noise P Q 1
    rw [Nat.cast_one] at h₁
    rw [pow_zero,Nat.cast_zero]
    linarith only [h₁,d_le_D m P Q]
  | succ j ih =>
    have ht' : 4*(2:ℝ)^j*ε ≤ 1 := by
      rw [pow_succ] at ht
      nlinarith only [ht,show 0 ≤ (2:ℝ)^j*ε by positivity]
    have hj' : toll k j ≤ C m k r := by
      unfold toll at *
      push_cast at hj
      linarith only [hj,Nat.cast_nonneg k (α:=ℝ)]
    specialize ih ht' hj'
    have hd := (aux _ ht' hj' ih).2
    have hh := (d_le_D m _ _).trans hd
    rw [d,M,← Z_add,← two_mul,← pow_succ'] at hh
    rw [Nat.cast_succ]
    linarith only [hh,ih]

theorem Strong.single_step (h : Strong m k r ε P Q l) (hk : 0 < k) (he : 0 < ε)
    (hc : 0 < C m k r) (j : ℕ) (ht : 4*(2:ℝ)^j*ε ≤ 1) (hj : toll k j ≤ C m k r) :
    let n := 2 * 2^j
    (2:ℝ)^j * ((Z P Q (n+1)).H - (Z P Q n).H) ≤ 2*D m P Q := by
  have hd := (d_le_D m _ _).trans (h.level hk he hc j ht hj).2.2
  rw [d,M,← Z_add,← two_mul] at hd
  have hh := Z_inc P Q (2^j) 1
  push_cast at hh
  dsimp only
  linarith only [hh,hd]

end
end Projections.Dilate.Anchor

