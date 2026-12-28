import Projections.ExactShinSymmetry
import Projections.ExactShinNonShannonCuts

/-
Adapted from C3bRecord at commit f1fde600a40895638dd1fa5d4051adcf8f8f33b1
https://github.com/Dimweaker/c3b-katz-tao-5435582-2985125

MIT License

Copyright (c) 2026 C3bRecord contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/


/-! # Entropy rows for the six-coordinate certificate -/

noncomputable section
namespace Projections.ExactShin.Ext
open Projections.ExactShin.Ext.Forms
universe u
variable {Ω G : Type u} [AddCommGroup G] {P : FinProb Ω} {q : Ω → Double G}

lemma pair (x y : Flat) :
    ent P (fun i => (obs q x i,obs q y i)) = H_flat P q (x ++ y) := by
  apply ent_eq_of_equiv
  intro i _ j _
  simp only [Prod.mk.injEq,obs_append]

lemma triple (x y z : Flat) :
    ent P (fun i => (obs q x i,obs q y i,obs q z i)) = H_flat P q (x ++ (y ++ z)) := by
  apply ent_eq_of_equiv
  intro i _ j _
  simp only [Prod.mk.injEq,obs_append]

lemma subRow (x y z : Flat) (hx : Deriv P q x z) (hy : Deriv P q y z) :
    0 ≤ H_flat P q x + H_flat P q y - H_flat P q z - H_flat P q (x ++ y) := by
  rw [← pair]
  exact ent_submod hx hy

lemma cutRow (x y z w : Flat) (k : ℕ) (hk : 3 ≤ k) :
    0 ≤ poly k (H_flat P q x) (H_flat P q y) (H_flat P q z)
      (H_flat P q (x ++ y)) (H_flat P q (x ++ z)) (H_flat P q (y ++ z))
      (H_flat P q (x ++ (y ++ z))) (H_flat P q (x ++ w)) (H_flat P q (y ++ w))
      (H_flat P q (x ++ (y ++ w))) (H_flat P q (z ++ w)) := by
  have h := ek_nonneg k hk P (obs q x) (obs q y) (obs q z) (obs q w)
  unfold E at h
  simp only [pair,triple] at h
  exact h

lemma cRow {α β γ : Type u} {f : Ω → α} {g : Ω → β} {l : Ω → γ}
    (h : CI P f g l) (x y z : Flat)
    (hx : ∀ i j, f i = f j ↔ obs q x i = obs q x j)
    (hy : ∀ i j, g i = g j ↔ obs q y i = obs q y j)
    (hz : ∀ i j, l i = l j ↔ obs q z i = obs q z j) :
    H_flat P q x + H_flat P q y - H_flat P q z - H_flat P q (x ++ y) = 0 := by
  have e : ent P (fun i => (f i,g i)) = H_flat P q (x ++ y) := by
    apply ent_eq_of_equiv; intro i _ j _; simp only [Prod.mk.injEq,hx,hy,obs_append]
  unfold CI at h
  rw [e,ent_eq_of_equiv (fun i _ j _ => hx i j),ent_eq_of_equiv (fun i _ j _ => hy i j),
    ent_eq_of_equiv (fun i _ j _ => hz i j)] at h
  exact h



lemma balanceRow (H : Q8 P q) :
    2 * H_flat P q [a,b,c,d,(0,0,0,0,1,0)] - H_flat P q [a,b,c,d] -
      H_flat P q [a,b,c,d,(0,0,0,0,1,0),(0,0,0,0,0,1)] = 0 := by
  have e₁ : H_flat P q [a,b,c,d,(0,0,0,0,1,0)] = ent P (fun i => (q i).toPoint) := by
    apply ent_eq_of_equiv
    intro i _ j _
    cases hi : q i with
    | mk p w =>
      cases hj : q j with
      | mk p' w' =>
        cases p; cases p'
        simp [obs,eval,a,b,c,d,hi,hj]
  have e₂ : H_flat P q [a,b,c,d] = ent P (fun i => (q i).four) := by
    apply ent_eq_of_equiv
    intro i _ j _
    simp [obs,eval,a,b,c,d,Point.four]
  have e₃ : H_flat P q [a,b,c,d,(0,0,0,0,1,0),(0,0,0,0,0,1)] = ent P q := by
    apply ent_eq_of_equiv
    intro i _ j _
    cases hi : q i with
    | mk p w =>
      cases hj : q j with
      | mk p' w' =>
        cases p; cases p'
        simp [obs,eval,a,b,c,d,hi,hj,and_assoc]
  rw [e₁,e₂,e₃,H.balance,sub_self]

lemma empty_row (P : FinProb Ω) (q : Ω → Double G) : H_flat P q [] = 0 :=
  ent_const (P:=P) ([] : List G)

end Projections.ExactShin.Ext
