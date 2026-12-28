import Projections.DilateManySplit
import Projections.DilateNoise

namespace Projections.Dilate.Many

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

open Projections.Dilate.Dist

namespace Copies
variable {n : ℕ} (s : Copies G F n)


variable {E : Type} [AddCommGroup E] {m : ℕ}

def add (t : Copies G E m) : Copies G (F × E) (n+m) where
  dup := fun P => (s.dup P).prod (t.dup P)
  entropy := by
    intro P
    rw [H_prod,s.entropy,t.entropy,Nat.cast_add,add_mul]
  linear := fun P Q => by rw [cv_prod,s.linear,t.linear]
  scalar := fun P a => by rw [sc_prod,s.scalar P a,t.scalar]
  f := s.f.comp (AddMonoidHom.fst _ _) + t.f.comp (AddMonoidHom.snd _ _)

def one (G : Type) [AddCommGroup G] (a : ℤ) : Copies G G 1 where
  dup := id
  entropy := by simp
  linear := fun _ _ => rfl
  scalar := fun _ _ => rfl
  f := a • AddMonoidHom.id G

def rest (G : Type) [AddCommGroup G] : Copies G (G × G × G) 3 :=
  (one G 1).add ((one G (-1)).add (one G (-1)))

def sample (P : Dist G) := (s.dup P).map s.f

theorem sample_add (t : Copies G E m) (P : Dist G) :
    (s.add t).sample P = (s.sample P).cv (t.sample P) := by
  ext u
  simp only [add,sample,ev_prod,ev_cv,ev_map]
  rfl

theorem sample_one (P : Dist G) (a : ℤ) : (one G a).sample P = P.sc a := rfl

theorem probe_add (t : Copies G E m) (P : Dist G) :
    (s.add t).probe P = (s.probe P).cv (t.sample P) := by
  rw [probe,probe,cv_assoc]
  exact congrArg P.cv (s.sample_add t P)

theorem probe_rest (P : Dist G) : (rest G).probe P = noise P P := by
  change P.cv ((rest G).sample P) = _
  rw [rest,sample_add,sample_add,sample_one,sample_one,sc_one,noise,sc_cv,cv_assoc]

def full (G : Type) [AddCommGroup G] : Copies G (G × G × G × G) 4 :=
  (one G 1).add (rest G)

theorem sample_full (P : Dist G) : (full G).sample P = noise P P := by
  rw [full,sample_add,sample_one,sc_one]
  exact probe_rest P

theorem exists_noise (P : Dist G) (m : ℕ) (hm : 0 < m) :
    ∃ (F : Type) (_ : AddCommGroup F) (n : ℕ) (s : Copies G F n),
      n+1 = 4*m ∧ s.probe P = Z P P m := by
  induction m,hm using Nat.le_induction with
  | base =>
    exact ⟨_,inferInstance,3,rest G,rfl,by rw [probe_rest,Z,rep_one]⟩
  | succ m _ ih =>
    obtain ⟨E,i,j,t,hj,ht⟩ := ih
    exact ⟨E × G × G × G × G,inferInstance,j+4,t.add (full G),by omega,
      by rw [probe_add,sample_full,ht]; rfl⟩

end Copies

end
end Projections.Dilate.Many

