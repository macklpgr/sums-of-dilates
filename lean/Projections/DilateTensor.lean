import Projections.DilatePrice

namespace Projections.Dilate

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

open Projections.Dilate.Dist

theorem Dist.sc_prod (P : Dist G) (L : Dist F) (a : ℤ) :
    (P.prod L).sc a = (P.sc a).prod (L.sc a) := by
  ext t
  simp only [ev_prod,ev_sc,Prod.smul_mk]

theorem Dist.cv_prod (P Q : Dist G) (L T : Dist F) :
    (P.prod L).cv (Q.prod T) = (P.cv Q).prod (L.cv T) := by
  ext t
  simp only [ev_prod,ev_cv,Prod.mk_add_mk]
  exact P.ev_congr fun x _ =>
    ev_swap L Q (fun y u => T.ev (fun v => t (x+u,y+v)))

omit [AddCommGroup G] [AddCommGroup F] in
theorem M_prod (P Q : Dist G) (L T : Dist F) :
    M (P.prod L) (Q.prod T) = M P Q + M L T := by
  simp only [M,H_prod]
  ring

theorem self_prod (P : Dist G) (L : Dist F) : self (P.prod L) = self P + self L := by
  rw [self,self,self,sc_prod,cv_prod,H_prod,H_prod]
  ring

theorem R_prod (a b : ℤ) (P Q : Dist G) (L T : Dist F) :
    R a b (P.prod L) (Q.prod T) = R a b P Q + R a b L T := by
  simp only [R,M_prod,sc_prod,cv_prod,H_prod]
  ring

theorem R_swap (a b : ℤ) (P Q : Dist G) : R a b Q P = R a b P Q := by
  rw [R,R,M_comm Q,cv_comm (Q.sc a),cv_comm (Q.sc b),add_comm]

theorem R_comm (a b : ℤ) (P Q : Dist G) : R a b P Q = R b a P Q := by
  rw [R,R,add_comm]

/-- Realization of a pair of sums by independent product inputs. All
properties needed in a projection step are stable under concatenation. -/
structure Row (m : Bool) (a b : ℤ) (P Q : Dist G) (n : ℕ) (X Y : Dist G) where
  F : Type
  grp : AddCommGroup F
  L : Dist F
  T : Dist F
  f : letI := grp; F →+ G
  fst : L.map f = X
  snd : T.map f = Y
  cost : letI := grp; D m L T ≤ n * D m P Q
  target : letI := grp; R a b L T = n * R a b P Q
  fee : letI := grp; self L + self T ≤ 4*n*D m P Q

attribute [instance] Row.grp

namespace Row

variable {P Q X Y U V : Dist G} {a b : ℤ} {n l : ℕ} {m : Bool}

/-- The product row on the direct product of the two free groups. -/
def join (p : Row m a b P Q n X Y) (q : Row m a b P Q l U V) :
    Row m a b P Q (n+l) (X.cv U) (Y.cv V) where
  F := p.F × q.F
  grp := inferInstance
  L := p.L.prod q.L
  T := p.T.prod q.T
  f := (p.f.comp (AddMonoidHom.fst _ _)) + (q.f.comp (AddMonoidHom.snd _ _))
  fst := by
    conv_rhs => rw [← p.fst,← q.fst]
    ext t
    simp only [ev_map,ev_prod,ev_cv]
    rfl
  snd := by
    conv_rhs => rw [← p.snd,← q.snd]
    ext t
    simp only [ev_map,ev_prod,ev_cv]
    rfl
  cost := by
    have h := D_prod_le m p.L p.T q.L q.T
    rw [Nat.cast_add,add_mul]
    exact h.trans (add_le_add p.cost q.cost)
  target := by rw [R_prod,p.target,q.target,Nat.cast_add,add_mul]
  fee := by
    rw [self_prod,self_prod,Nat.cast_add]
    linarith only [p.fee,q.fee]

end Row

end
end Projections.Dilate

