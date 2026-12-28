import Projections.DilateExtreme
import Projections.DilateRows
import Projections.DilateSplit
import Projections.DilateSplitInd

namespace Projections.Dilate

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

/-! # The one-coordinate bound at a near maximizer

The number n below counts free coordinates, not the pivot. For independent
coarse observations, the loss per free coordinate only comes from the
tolerance in choosing the original pair.
-/

open Projections.Dilate.Dist

variable {P Q W : Dist G} {a b : ℤ} {ε : ℝ} {n : ℕ}

theorem M_self (P : Dist α) : M P P = P.H := by unfold M; ring

theorem Near.upper (h : Near true a b P Q ε) (hc : 0 < best true a b)
    (hw : Sees true a b P Q n W) :
    best true a b * (D true W W - D true P Q) ≤
      (4+ε) * n * D true P Q + (W.H - M P Q) := by
  obtain ⟨X,Y,⟨p⟩,h₁,h₂⟩ := hw
  have s := split (a := a) (b := b) hc (best_spec true a b) P Q p.L p.T p.f
  rw [p.fst,p.snd,h₁,h₂,M_self,p.target] at s
  have hD := mul_le_mul_of_nonneg_left p.cost hc.le
  have hT := mul_le_mul_of_nonneg_left h.opt.le (show 0 ≤ (n:ℝ) by positivity)
  linarith only [s,hD,hT,p.fee]

theorem Near.ind_upper (h : Near false a b P Q ε) (hc : 0 < best false a b)
    (hw : Sees false a b P Q n W) :
    best false a b * (d W W - d P Q) ≤
      ε * n * d P Q + (W.H - M P Q) := by
  obtain ⟨X,Y,⟨p⟩,h₁,h₂⟩ := hw
  have s := split_ind (a := a) (b := b) hc (best_spec false a b) P Q p.L p.T p.f
  rw [p.fst,p.snd,h₁,h₂,M_self,p.target] at s
  have hD := mul_le_mul_of_nonneg_left p.cost hc.le
  have hT := mul_le_mul_of_nonneg_left h.opt.le (show 0 ≤ (n:ℝ) by positivity)
  rw [← D_false W,← D_false P]
  linarith only [s,hD,hT]

theorem d_Z_Z (P Q : Dist G) (n : ℕ) :
    d (Z P Q n) (Z P Q n) = (Z P Q (2*n)).H - (Z P Q n).H := by
  rw [d,M_self,two_mul, Z_add]

theorem Near.maximal (h : Near true a b P Q 1) (hc : 0 < best true a b) :
    MaxControl P Q (best true a b) where
  pos := hc
  init := Z_bound P Q true
  grow := by
    intro n hn
    have e := h.upper hc (Sees.Z_row _ _ _ _ _ n hn)
    have hc' := mul_le_mul_of_nonneg_left (d_le_D true (Z P Q n) (Z P Q n)) hc.le
    rw [d_Z_Z] at hc'
    have ht : ((4*n-1:ℕ):ℝ) ≤ 4*n := by exact_mod_cast Nat.sub_le (4*n) 1
    have he := mul_le_mul_of_nonneg_right ht h.pos.le
    linarith only [e,hc',he,Z_bound P Q true n hn]
  step := by
    intro n j e f hn
    apply le_trans (h.upper hc (Sees.carrier_row _ _ _ _ _ n j e f hn))
    refine add_le_add ?_ le_rfl
    apply mul_le_mul_of_nonneg_right _ h.pos.le
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    linarith

theorem Near.independent (h : Near false a b P Q ε) (hc : 0 < best false a b)
    {N : ℕ} (he : 0 ≤ ε) (hN : ε * (4*N) ≤ 1) :
    IndControl P Q (best false a b) N where
  pos := hc
  init := by
    simpa only [Nat.cast_one,mul_one,D_false] using Z_bound P Q false 1 (by decide)
  grow := by
    intro n hn hl
    have e := h.ind_upper hc (Sees.Z_row _ _ _ _ _ n hn)
    rw [d_Z_Z] at e
    apply le_trans e
    refine add_le_add ?_ le_rfl
    apply mul_le_of_le_one_left (d_nonneg P Q)
    apply le_trans _ hN
    apply mul_le_mul_of_nonneg_left _ he
    exact_mod_cast (show 4*n-1 ≤ 4*N by omega)

end
end Projections.Dilate

