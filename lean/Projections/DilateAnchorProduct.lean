import Projections.DilateAnchorRestore

namespace Projections.Dilate.Anchor

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

open Projections.Dilate.Dist Projections.Dilate.Many


variable {n p : ℕ} {E : Type} [AddCommGroup E]

theorem mix_product (s : Copies G F n) (t : Copies G E p) (L : Dist F) (T : Dist E)
    (l : Terms G) :
    Many.mix (L.prod T) (applyTo (s.add t).dup l) =
    (Many.mix L (applyTo s.dup l)).prod (Many.mix T (applyTo t.dup l)) := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    change (((s.dup z.2).prod (t.dup z.2)).sc z.1).cv
      (Many.mix (L.prod T) (applyTo (s.add t).dup l)) = _
    rw [ih,sc_prod,cv_prod]
    rfl

theorem cost_product (s : Copies G F n) (t : Copies G E p) (L : Dist F) (T : Dist E)
    (l : Terms G) :
    cost (L.prod T) (applyTo (s.add t).dup l) =
    cost L (applyTo s.dup l) + cost T (applyTo t.dup l) := by
  induction l with
  | nil => exact (zero_add _).symm
  | cons z l ih =>
    change d (L.prod T) ((s.dup z.2).prod (t.dup z.2)) +
      cost (L.prod T) (applyTo (s.add t).dup l) =
      d L (s.dup z.2)+cost L (applyTo s.dup l) + (d T (t.dup z.2)+cost T (applyTo t.dup l))
    rw [ih,d,cv_prod,H_prod,M_prod,d,d]
    ring

theorem value_product (s : Copies G F n) (t : Copies G E p) (A B : Dist F) (L T : Dist E)
    (l : Terms G) :
    value (A.prod L) (B.prod T) (applyTo (s.add t).dup l) =
    value A B (applyTo s.dup l) + value L T (applyTo t.dup l) := by
  simp only [value,price,cost_product,gain,mix_product,H_prod]
  ring

structure Rows (m : Bool) (P Q : Dist G) (l : Terms G) (n : ℕ) (U V : Dist G) where
  E : Type
  grp : AddCommGroup E
  s : letI := grp; Copies G E n
  L : Dist E
  T : Dist E
  fst : letI := grp; L.map s.f = U
  snd : letI := grp; T.map s.f = V
  den : letI := grp; D m L T ≤ n * D m P Q
  num : letI := grp; value L T (applyTo s.dup l) = n * value P Q l

attribute [instance] Rows.grp

namespace Rows
variable {P Q U V Y Z : Dist G} {l : Terms G} {m : Bool}

def single (m : Bool) (P Q : Dist G) (l : Terms G) (a : ℤ) :
    Rows m P Q l 1 (P.sc a) (Q.sc a) where
  E := G
  grp := inferInstance
  s := Copies.one G a
  L := P
  T := Q
  fst := rfl
  snd := rfl
  den := by rw [Nat.cast_one,one_mul]
  num := by
    rw [Nat.cast_one,one_mul]
    have h : applyTo (Copies.one G a).dup l = l := by
      change List.map (fun z : ℤ × Dist G => (z.1,z.2)) l = l
      exact List.map_id (l:=l)
    rw [h]

def swap (z : Rows m P Q l n U V) : Rows m P Q l n V U where
  E := z.E
  grp := z.grp
  s := z.s
  L := z.T
  T := z.L
  fst := z.snd
  snd := z.fst
  den := (D_comm _ _ _).le.trans z.den
  num := (value_symm _ _ _).trans z.num

def join (a : Rows m P Q l n U V) (b : Rows m P Q l p Y Z) :
    Rows m P Q l (n+p) (U.cv Y) (V.cv Z) where
  E := a.E × b.E
  grp := inferInstance
  s := a.s.add b.s
  L := a.L.prod b.L
  T := a.T.prod b.T
  fst := by
    conv_rhs => rw [← a.fst,← b.fst]
    ext u
    simp only [ev_map,ev_prod,ev_cv]
    rfl
  snd := by
    conv_rhs => rw [← a.snd,← b.snd]
    ext u
    simp only [ev_map,ev_prod,ev_cv]
    rfl
  den := by
    rw [Nat.cast_add,add_mul]
    exact (D_prod_le ..).trans (add_le_add a.den b.den)
  num := by rw [value_product,a.num,b.num,Nat.cast_add,add_mul]

end Rows

end
end Projections.Dilate.Anchor

