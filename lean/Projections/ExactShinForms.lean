import Projections.ExactShinQ8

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


/-! # Integer linear forms on the two-page coupling -/

noncomputable section
namespace Projections.ExactShin.Ext
universe u
variable {Ω G : Type u} [AddCommGroup G]

/-! A matrix row may use only integer coefficients: no saturation, including by 2. -/
abbrev Form := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
abbrev Flat := List Form

def eval (p : Double G) (r : Form) := r.1 • p.a + r.2.1 • p.b + r.2.2.1 • p.c +
    r.2.2.2.1 • p.d + r.2.2.2.2.1 • p.t + r.2.2.2.2.2 • p.w

def obs (q : Ω → Double G) (x : Flat) (i : Ω) := x.map (eval (q i))

def H_flat (P : FinProb Ω) (q : Ω → Double G) (x : Flat) := ent P (obs q x)

variable {P : FinProb Ω} {q : Ω → Double G}
lemma obs_append (x y : Flat) (i j : Ω) :
    obs q (x ++ y) i = obs q (x ++ y) j ↔ obs q x i = obs q x j ∧ obs q y i = obs q y j := by
  simp only [obs,List.map_append]
  constructor
  · intro e
    exact ⟨List.append_inj_left e (by simp),List.append_inj_right e (by simp)⟩
  rintro ⟨a,b⟩; rw [a,b]

def mix : List ℤ → Flat → Form
  | k::s,r::x => k • r + mix s x
  | _,_ => 0

def mat (m : List (List ℤ)) (x : Flat) := m.map fun r => mix r x

private lemma mix_eq {p p' : Double G} (s : List ℤ) (x : Flat)
    (h : x.map (eval p) = x.map (eval p')) : eval p (mix s x) = eval p' (mix s x) := by
  induction s generalizing x with
  | nil => simp [eval,mix]
  | cons k s ih =>
    cases x with
    | nil => simp [eval,mix]
    | cons r x =>
      have e (a : Double G) : eval a (mix (k::s) (r::x)) =
          k • eval a r + eval a (mix s x) := by
        simp [mix,eval,add_smul,smul_add,mul_smul]
        abel
      simp only [List.map_cons,List.cons.injEq] at h
      rw [e,e,h.1,ih x h.2]

/-- Certificate of functional determination from an integer matrix. -/
def Deriv (P : FinProb Ω) (q : Ω → Double G) (x y : Flat) := Factors P (obs q y) (obs q x)

lemma span {x y : Flat} (m : List (List ℤ)) (h : mat m x = y) : Deriv P q x y := by
  subst y
  intro i _ j _ e
  simp only [obs,mat,List.map_map]
  apply List.map_congr_left
  exact fun r _ => mix_eq r x e

lemma Deriv.trans {x y z : Flat} (h : Deriv P q x y) (g : Deriv P q y z) : Deriv P q x z :=
  fun i a j b e => g i a j b (h i a j b e)

lemma H_span {x y : Flat} (h : Deriv P q x y) (g : Deriv P q y x) :
    H_flat P q x = H_flat P q y := le_antisymm (ent_le_of_factor g) (ent_le_of_factor h)

namespace Forms
def a : Form := (1,0,0,0,0,0)
def b : Form := (0,1,0,0,0,0)
def c : Form := (0,0,1,0,0,0)
def d : Form := (0,0,0,1,0,0)
def u' : Form := (1,0,0,0,1,0)
def v' : Form := (0,1,0,0,-1,0)
def s : Form := (1,1,0,0,0,0)

def dp : Form := (0,0,0,1,0,1)
def cp : Form := (0,0,1,0,0,-1)

def vx : ℕ → Form | 2 | 3 | 6 => d | 4 | 5 => u' | 8 | 9 => dp | _ => a
def vy : ℕ → Form | 1 | 3 | 5 => c | 4 | 6 => v' | 7 | 9 => cp | _ => b

private lemma flip_inj (H : Q8 P q) {X Y : Point G → G}
    (g : DiffInj P (fun i => X (q i).toPoint) (fun i => Y (q i).toPoint)) :
    DiffInj P (fun i => X (q i).flip.toPoint) (fun i => Y (q i).flip.toPoint) := by
  intro i hi j hj
  obtain ⟨i',hi',e⟩ := H.closed i hi
  obtain ⟨j',hj',f⟩ := H.closed j hj
  dsimp only
  rw [← e,← f]
  exact g i' hi' j' hj'

lemma vertex (H : Q8 P q) (n : ℕ) :
    DiffInj P (fun i => eval (q i) (vx n)) (fun i => eval (q i) (vy n)) := by
  match n with
  | 0 => simpa [eval,vx,vy,a,b] using H.front.v₀
  | 1 => simpa [eval,vx,vy,a,c] using H.front.v₁
  | 2 => simpa [eval,vx,vy,d,b] using H.front.v₂
  | 3 => simpa [eval,vx,vy,d,c] using H.front.v₃
  | 4 => simpa [eval,vx,vy,u',v',Point.u',Point.v',sub_eq_add_neg] using H.front.v₄
  | 5 => simpa [eval,vx,vy,u',c,Point.u'] using H.front.v₅
  | 6 => simpa [eval,vx,vy,d,v',Point.v',sub_eq_add_neg] using H.front.v₆
  | 7 => simpa [eval,vx,vy,a,cp,Double.flip,Point.v',sub_eq_add_neg] using
      (flip_inj H (X:=Point.d) (Y:=Point.v') H.front.v₆)
  | 8 => simpa [eval,vx,vy,dp,b,Double.flip,Point.u'] using
      (flip_inj H (X:=Point.u') (Y:=Point.c) H.front.v₅)
  | 9 => simpa [eval,vx,vy,dp,cp,Double.flip,Point.u',Point.v',sub_eq_add_neg] using
      (flip_inj H (X:=Point.u') (Y:=Point.v') H.front.v₄)
  | _+10 => simpa [eval,vx,vy,a,b] using H.front.v₀

lemma augment (H : Q8 P q) {x : Flat} (n : ℕ) (w : List ℤ)
    (e : mix w x = vx n - vy n) : Deriv P q x (vx n :: x) := by
  intro i hi j hj h
  have hh := mix_eq (p := q i) (p' := q j) w x h
  have hs (p : Double G) (r s : Form) : eval p (r-s) = eval p r - eval p s := by
    simp [eval,sub_smul]; abel
  rw [e,hs,hs] at hh
  exact congrArg₂ List.cons (vertex H n i hi j hj hh).1 h


end Forms
end Projections.ExactShin.Ext
