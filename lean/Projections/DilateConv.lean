import Projections.DilateBasic

namespace Projections.Dilate.Dist

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

section Entropy

variable {δ : Type}

theorem subadd (P : Dist α) (f : α → β) (g : α → γ) :
    (P.map (fun x => (f x,g x))).H ≤ (P.map f).H + (P.map g).H := by
  rw [H_map, H_map, H_map]
  exact Cross.subadd P.raw f g

theorem H_pair (P : Dist (α × β)) : P.H ≤ (P.map Prod.fst).H + (P.map Prod.snd).H := by
  simpa only [show (fun x : α × β => (x.1,x.2)) = id from rfl,map_id] using
    P.subadd Prod.fst Prod.snd

theorem H_mono (P : Dist α) {f : α → β} {g : α → γ}
    (h : ∀ x y, g x = g y → f x = f y) : (P.map f).H ≤ (P.map g).H := by
  rw [H_map, H_map]
  exact ent_le_of_factor (fun x _ y _ => h x y)

theorem H_inj (P : Dist α) {f : α → β} (hf : Function.Injective f) :
    (P.map f).H = P.H := by
  apply le_antisymm (P.H_map_le f)
  rw [H_map]
  exact ent_le_of_factor (g := f) (f := id) (fun _ _ _ _ e => hf e)

theorem H_link (P : Dist α) (Q : Dist β) (f : α × β → γ) (g : α → δ)
    (h : ∀ x y, f x = f y → g x.1 = g y.1)
    (hk : ∀ x i j, f (x,i) = f (x,j) → i = j) :
    (P.map g).H + Q.H ≤ ((P.prod Q).map f).H := by
  have e := ent_submod (P := (P.prod Q).raw) (z := fun x => g x.1)
    (f := f) (g := Prod.fst) (fun x _ y _ => h x y)
    (fun _ _ _ _ he => congrArg g he)
  have hi : Function.Injective (fun x : α × β => (f x,x.1)) := by
    rintro ⟨u,i⟩ ⟨v,j⟩ he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    change u = v at h₂
    subst v
    rw [hk _ i j h₁]
  rw [← H_map,← H_map,← H_map,← H_map,H_inj _ hi,H_prod,map_fst,
    ← map_map (P.prod Q) Prod.fst g,map_fst] at e
  linarith

end Entropy

theorem ev_cv (P Q : Dist G) (t : G → ℝ) :
    (P.cv Q).ev t = P.ev (fun x => Q.ev (fun y => t (x+y))) := by
  rw [cv, ev_map, ev_prod]

theorem cv_assoc (P Q S : Dist G) : (P.cv Q).cv S = P.cv (Q.cv S) := by
  ext t
  simp only [ev_cv, add_assoc]

theorem cv_comm (P Q : Dist G) : P.cv Q = Q.cv P := by
  ext t
  rw [ev_cv,ev_cv,ev_swap P Q (fun x y => t (x + y))]
  simp only [add_comm]

theorem cv_left_comm (P Q S : Dist G) : P.cv (Q.cv S) = Q.cv (P.cv S) := by
  rw [← cv_assoc,cv_comm P,cv_assoc]

theorem cv_right_comm (P Q S : Dist G) : (P.cv Q).cv S = (P.cv S).cv Q := by
  rw [cv_assoc,cv_comm Q,cv_assoc]

theorem cv_zero (P : Dist G) : P.cv (point 0) = P := by
  ext t
  simp only [ev_cv,ev_point,add_zero]

theorem zero_cv (P : Dist G) : (point 0).cv P = P := by rw [cv_comm,cv_zero]

theorem map_cv (P Q : Dist G) (f : G →+ F) :
    (P.cv Q).map f = (P.map f).cv (Q.map f) := by
  ext t
  simp only [ev_cv,ev_map,map_add]


theorem ev_sc (P : Dist G) (a : ℤ) (t : G → ℝ) :
    (P.sc a).ev t = P.ev (fun x => t (a • x)) := P.ev_map _ t

theorem sc_cv (P Q : Dist G) (a : ℤ) :
    (P.cv Q).sc a = (P.sc a).cv (Q.sc a) := by
  ext t
  simp only [ev_sc,ev_cv,smul_add]

theorem sc_sc (P : Dist G) (a b : ℤ) : (P.sc a).sc b = P.sc (b*a) := by
  ext t
  simp only [ev_sc,mul_smul]

theorem sc_one (P : Dist G) : P.sc 1 = P := by
  ext t
  simp only [ev_sc,one_smul]

theorem sc_zero (P : Dist G) : P.sc 0 = point 0 := by
  ext t
  simp only [ev_sc,zero_smul,ev_const,ev_point]

theorem sc_point (x : G) (a : ℤ) : (point x).sc a = point (a • x) :=
  map_point _ _

theorem rep_zero (P : Dist G) : P.rep 0 = point 0 := rfl
theorem rep_succ (P : Dist G) (n : ℕ) : P.rep (n+1) = (P.rep n).cv P := rfl
theorem rep_one (P : Dist G) : P.rep 1 = P := zero_cv P

theorem rep_add (P : Dist G) (m n : ℕ) : P.rep (m+n) = (P.rep m).cv (P.rep n) := by
  induction n with
  | zero => rw [Nat.add_zero,rep_zero,cv_zero]
  | succ n ih => rw [← Nat.add_assoc,rep_succ,ih,rep_succ,cv_assoc]

theorem sc_rep (P : Dist G) (a : ℤ) (n : ℕ) : (P.rep n).sc a = (P.sc a).rep n := by
  induction n with
  | zero => rw [rep_zero,rep_zero,sc_point,smul_zero]
  | succ n ih => rw [rep_succ,rep_succ,sc_cv,ih]

theorem H_neg (P : Dist G) : (P.sc (-1)).H = P.H := by
  apply H_inj
  simp [Function.Injective]

theorem H_cv_right (P Q : Dist G) : Q.H ≤ (P.cv Q).H := by
  have h := H_link P Q (fun x => x.1+x.2) (fun _ => ())
    (fun _ _ _ => rfl) (fun _ _ _ e => add_left_cancel e)
  rw [H_map, ent_const,zero_add] at h
  exact h

theorem H_cv_left (P Q : Dist G) : P.H ≤ (P.cv Q).H := by rw [cv_comm]; exact H_cv_right _ _


end
end Projections.Dilate.Dist

