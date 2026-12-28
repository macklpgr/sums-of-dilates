import Projections.DilateTensor

namespace Projections.Dilate

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

open Projections.Dilate.Dist

namespace Row

variable {P Q X Y U V : Dist G} {a b : ℤ} {n l : ℕ} {m : Bool}

def first (m : Bool) (a b : ℤ) (P Q : Dist G) : Row m a b P Q 1 P Q where
  F := G
  grp := inferInstance
  L := P
  T := Q
  f := AddMonoidHom.id _
  fst := map_id _
  snd := map_id _
  cost := by rw [Nat.cast_one,one_mul]
  target := by rw [Nat.cast_one,one_mul]
  fee := by
    have h := self_le Q P
    rw [d_comm] at h
    rw [Nat.cast_one]
    linarith [self_le P Q,d_le_D m P Q]

def swap (p : Row m a b P Q n X Y) : Row m a b P Q n Y X where
  F := p.F
  grp := p.grp
  L := p.T
  T := p.L
  f := p.f
  fst := p.snd
  snd := p.fst
  cost := (D_comm m p.T p.L).le.trans p.cost
  target := (R_swap a b p.L p.T).trans p.target
  fee := (add_comm _ _).le.trans p.fee

def scale (p : Row m a b P Q n X Y) (t : ℤ) : Row m a b P Q n (X.sc t) (Y.sc t) where
  F := p.F
  grp := p.grp
  L := p.L
  T := p.T
  f := t • p.f
  fst := by
    conv_rhs => rw [← p.fst,sc,Dist.map_map]
    rfl
  snd := by
    conv_rhs => rw [← p.snd,sc,Dist.map_map]
    rfl
  cost := p.cost
  target := p.target
  fee := p.fee

theorem pair (m : Bool) (a b : ℤ) (P Q : Dist G) :
    Nonempty (Row m a b P Q 2 (P.cv Q) (P.cv Q)) := by
  let p := first m a b P Q
  have h : Nonempty (Row m a b P Q 2 (P.cv Q) (Q.cv P)) := ⟨p.join p.swap⟩
  rw [cv_comm Q] at h
  exact h

theorem chunk (m : Bool) (a b : ℤ) (P Q : Dist G) :
    Nonempty (Row m a b P Q 4 (noise P Q) (noise P Q)) := by
  obtain ⟨p⟩ := pair m a b P Q
  exact ⟨p.join (p.scale (-1))⟩

theorem copies (m : Bool) (a b : ℤ) (P Q : Dist G) (n : ℕ) (hn : 0 < n) :
    Nonempty (Row m a b P Q (4*n) (Z P Q n) (Z P Q n)) := by
  induction n,hn using Nat.le_induction with
  | base =>
    rw [Z,rep_one]
    exact chunk m a b P Q
  | succ n _ ih =>
    obtain ⟨p⟩ := ih
    obtain ⟨q⟩ := chunk m a b P Q
    rw [Nat.mul_succ]
    exact ⟨p.join q⟩

theorem digits (m : Bool) (a b : ℤ) (P Q : Dist G) (e f : ℤ) :
    Nonempty (Row m a b P Q 4 (digitLaw P Q e f) (digitLaw P Q e f)) := by
  obtain ⟨p⟩ := pair m a b P Q
  exact ⟨(p.scale e).join (p.scale f)⟩

end Row

/-- The common observer has a pivot of coefficient one, in the same
position for each parent. The size counts only the free coordinates. -/
def Sees (m : Bool) (a b : ℤ) (P Q : Dist G) (n : ℕ) (W : Dist G) :=
  ∃ X Y, Nonempty (Row m a b P Q n X Y) ∧ P.cv X = W ∧ Q.cv Y = W

namespace Sees

variable {P Q W U : Dist G} {a b : ℤ} {n l : ℕ} {m : Bool}

theorem append (h : Sees m a b P Q n W) (p : Row m a b P Q l U U) :
    Sees m a b P Q (n+l) (W.cv U) := by
  obtain ⟨X,Y,⟨q⟩,hx,hy⟩ := h
  exact ⟨X.cv U,Y.cv U,⟨q.join p⟩,by rw [← cv_assoc,hx],by rw [← cv_assoc,hy]⟩

theorem chunk (m : Bool) (a b : ℤ) (P Q : Dist G) :
    Sees m a b P Q 3 (noise P Q) := by
  let p := (Row.first m a b P Q).swap
  obtain ⟨q⟩ := Row.pair m a b P Q
  refine ⟨_,_,⟨p.join (q.scale (-1))⟩,?_,?_⟩
  · rw [← cv_assoc,noise]
  · rw [← cv_assoc,cv_comm Q,noise]

theorem Z_row (m : Bool) (a b : ℤ) (P Q : Dist G) (n : ℕ) (hn : 0 < n) :
    Sees m a b P Q (4*n-1) (Z P Q n) := by
  induction n,hn using Nat.le_induction with
  | base =>
    rw [Z,rep_one]
    exact chunk m a b P Q
  | succ n hn ih =>
    obtain ⟨p⟩ := Row.chunk m a b P Q
    rw [show 4*(n+1)-1 = (4*n-1)+4 by omega]
    exact ih.append p

theorem carrier_row (m : Bool) (a b : ℤ) (P Q : Dist G) (n j : ℕ) (e f : ℤ) (hn : 0 < n) :
    Sees m a b P Q (8*n+3) (carrier P Q n j e f) := by
  obtain ⟨p⟩ := Row.copies m a b P Q n hn
  obtain ⟨q⟩ := Row.digits m a b P Q e f
  rw [show 8*n+3 = (4*n-1)+4*n+4 by omega]
  exact ((Z_row m a b P Q n hn).append (p.scale (2^j))).append q

end Sees

end
end Projections.Dilate

