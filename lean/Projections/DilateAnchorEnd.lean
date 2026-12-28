import Projections.DilateAnchorDigit

namespace Projections.Dilate.Anchor

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

open Projections.Dilate.Dist Projections.Dilate.Many


def rate (m : Bool) (s t : ℕ) := coeff m*t*s

theorem use_noise (P Q N : Dist G) {w : List ℤ} (hu : ∃ V : Dist G, N = V.cv P)
    (hv : ∃ V : Dist G, N = V.cv Q) :
    basic P Q w ≤ (roll P N w).H-M P Q := by
  have hh (Q : Dist G) (h : ∃ V : Dist G, N = V.cv Q) :
      (roll P Q w).H ≤ (roll P N w).H := by
    obtain ⟨V,rfl⟩ := h
    rw [roll_left]
    exact H_cv_right _ _
  unfold basic
  linarith only [hh P hu,hh Q hv]

theorem covers (P Q : Dist G) {b : ℕ} (hb : 0 < b) :
    (∃ V : Dist G, Z P Q b = V.cv P) ∧ (∃ V : Dist G, Z P Q b = V.cv Q) := by
  let V := (Z P Q (b-1)).cv ((P.cv Q).sc (-1))
  have h : Z P Q b = V.cv (P.cv Q) := by
    conv_lhs => rw [show b = (b-1)+1 by omega,Z_add,show Z P Q 1 = noise P Q from rep_one _,noise,cv_comm (P.cv Q)]
    exact (cv_assoc ..).symm
  rw [h]
  refine ⟨⟨V.cv Q,?_⟩,⟨V.cv P,(cv_assoc ..).symm⟩⟩
  rw [cv_comm P Q,cv_assoc V Q P]

variable {m : Bool} {k r : ℕ} {ε : ℝ} {P Q : Dist G} {l : Terms G}


theorem Strong.end_bound (h : Strong m k r ε P Q l) (hk : 0 < k) (he : 0 < ε)
    (hc : 0 < C m k r) {u t s : ℕ} (hu : k ≤ 2^u) (ht : 4*(2:ℝ)^bits u t*ε ≤ 1)
    (hj : toll k (bits u t) ≤ C m k r) (hr : r ≤ t*s) :
    let N := Z P Q (2^bits u t)
    (C m k r-ε)*D m P Q < (N.H-M P Q)+s*((coeff m*t+188)*D m N N+4*D m P Q) := by
  let N := Z P Q (2^bits u t)
  have hs : Many.fits (t*s) (l.map Prod.fst) := fun a ha =>
    (h.fits a ha).trans_le (Nat.pow_le_pow_right (by decide) hr)
  have h₁ := blocks (t:=t) (k:=k) (l:=s) (c:=4*D m P Q) P N m
    (fun _ ha hl => (h.digits hk he hc hu ht hj ha hl).1) hs (by rw [List.length_map,h.len])
  have h₂ := blocks (t:=t) (k:=k) (l:=s) (c:=4*D m P Q) Q N m
    (fun _ ha hl => (h.digits hk he hc hu ht hj ha hl).2) hs (by rw [List.length_map,h.len])
  obtain ⟨hp,hq⟩ := covers P Q (by positivity : 0 < 2^bits u t)
  have hu₁ := use_noise P Q N (w:=l.map Prod.fst) hp hq
  have hu₂ := use_noise Q P N (w:=l.map Prod.fst) hq hp
  rw [M_comm Q] at hu₂
  refine h.good.trans_le ?_
  linarith only [replace P Q l,price_nn P Q l,hu₁,hu₂,h₁,h₂]


end
end Projections.Dilate.Anchor

