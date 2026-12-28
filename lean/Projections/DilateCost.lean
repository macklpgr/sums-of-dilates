import Projections.DilateConv

namespace Projections.Dilate

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

variable {m : Bool} {P Q : Dist G} {W : Dist (G × G)} {c : ℝ}

def self (L : Dist G) := (L.cv (L.sc (-1))).H - L.H

omit [AddCommGroup G] in
theorem Joins.prod (m : Bool) (P Q : Dist G) : Joins m P Q (P.prod Q) :=
  ⟨P.map_fst Q, P.map_snd Q, fun _ => rfl⟩

theorem Joins.H_bound (h : Joins m P Q W) : W.out.H ≤ P.H + Q.H := by
  have e := W.H_pair
  rw [h.left,h.right] at e
  exact (W.H_map_le _).trans e

theorem cap_le (h : ∀ W : Dist (G × G), Joins m P Q W → W.out.H ≤ c) :
    cap m P Q ≤ c := by
  refine csSup_le ⟨_,P.prod Q,Joins.prod m P Q,rfl⟩ ?_
  rintro _ ⟨W,hw,rfl⟩
  exact h W hw

theorem le_cap (h : Joins m P Q W) : W.out.H ≤ cap m P Q := by
  refine le_csSup ⟨P.H + Q.H,?_⟩ ⟨W,h,rfl⟩
  rintro _ ⟨V,hv,rfl⟩
  exact hv.H_bound

theorem D_le (h : ∀ W : Dist (G × G), Joins m P Q W → W.out.H - M P Q ≤ c) :
    D m P Q ≤ c :=
  sub_le_iff_le_add.mpr (cap_le fun W hw => sub_le_iff_le_add.mp (h W hw))

theorem le_D (h : Joins m P Q W) : W.out.H - M P Q ≤ D m P Q :=
  sub_le_sub (le_cap h) le_rfl

theorem d_le_D (m : Bool) (P Q : Dist G) : d P Q ≤ D m P Q := le_D (Joins.prod m P Q)

theorem D_false (P Q : Dist G) : D false P Q = d P Q := by
  apply le_antisymm _ (d_le_D _ _ _)
  apply D_le
  intro W hw
  rw [hw.ind rfl]
  exact le_rfl

theorem d_nonneg (P Q : Dist G) : 0 ≤ d P Q := by
  unfold d M
  linarith [P.H_cv_left Q,P.H_cv_right Q]

theorem D_nonneg (m : Bool) (P Q : Dist G) : 0 ≤ D m P Q :=
  (d_nonneg P Q).trans (d_le_D m P Q)


omit [AddCommGroup G] in
theorem M_comm (P Q : Dist G) : M P Q = M Q P := by rw [M,M,add_comm]

theorem d_comm (P Q : Dist G) : d P Q = d Q P := by rw [d,d,M_comm,Dist.cv_comm]

omit [AddCommGroup G] in
theorem Joins.swap (h : Joins m P Q W) : Joins m Q P (W.map Prod.swap) where
  left := by rw [Dist.map_map]; exact h.right
  right := by rw [Dist.map_map]; exact h.left
  ind := by
    intro hm
    rw [h.ind hm]
    ext t
    rw [Dist.ev_map,Dist.ev_prod,Dist.ev_prod]
    exact Dist.ev_swap P Q (fun x y => t (y,x))

theorem D_swap (m : Bool) (P Q : Dist G) : D m P Q ≤ D m Q P := by
  apply D_le
  intro W hW
  have h : (W.map Prod.swap).out = W.out := by
    rw [Dist.out,Dist.out,Dist.map_map]
    simp only [Prod.fst_swap,Prod.snd_swap,add_comm]
  rw [M_comm,← h]
  exact le_D hW.swap

theorem D_comm (m : Bool) (P Q : Dist G) : D m P Q = D m Q P :=
  le_antisymm (D_swap m P Q) (D_swap m Q P)

omit [AddCommGroup G] [AddCommGroup F] in
theorem Joins.map (h : Joins m P Q W) (f g : G → F) :
    Joins m (P.map f) (Q.map g) (W.map (fun x => (f x.1,g x.2))) where
  left := by rw [Dist.map_map,← h.left,Dist.map_map]
  right := by rw [Dist.map_map,← h.right,Dist.map_map]
  ind := by
    intro hm
    rw [h.ind hm]
    ext t
    simp only [Dist.ev_map, Dist.ev_prod]

theorem D_prod_le (m : Bool) (P Q : Dist G) (L T : Dist F) :
    D m (P.prod L) (Q.prod T) ≤ D m P Q + D m L T := by
  apply D_le
  intro W hW
  have h₁ := le_D (hW.map Prod.fst Prod.fst)
  have h₂ := le_D (hW.map Prod.snd Prod.snd)
  rw [Dist.map_fst, Dist.map_fst, Dist.out, Dist.map_map] at h₁
  rw [Dist.map_snd, Dist.map_snd, Dist.out, Dist.map_map] at h₂
  have h := W.out.H_pair
  have e : M (P.prod L) (Q.prod T) = M P Q + M L T := by
    simp only [M,Dist.H_prod]
    ring
  rw [e]
  apply le_trans _ (add_le_add h₁ h₂)
  unfold Dist.out at h ⊢
  rw [Dist.map_map,Dist.map_map] at h
  simp only [Prod.fst_add, Prod.snd_add] at h
  linarith

end
end Projections.Dilate

