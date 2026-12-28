import Projections.ExactShinTwin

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


/-! # Q8 by coupling two Q7 laws over reversed base quadruples
This is the two-page system of the Q8_4A_not certificate of Tiruviluamala. -/

noncomputable section
namespace Projections.ExactShin

universe u
variable {Ω Λ G α β γ : Type u} [AddCommGroup G] {P : FinProb Ω} {Q : FinProb Λ}

private lemma ci_pull {f : Ω → α} {g : Ω → β} {z : Ω → γ} {s : Λ → Ω}
    (h : CI P f g z) (hs : SameLaw Q s P id) :
    CI Q (fun i => f (s i)) (fun i => g (s i)) (fun i => z (s i)) := by
  unfold CI
  rw [ent_eq_of_same_law (hs.map f), ent_eq_of_same_law (hs.map g),
    ent_eq_of_same_law (hs.map z), ent_eq_of_same_law (hs.map (fun i => (f i,g i)))]
  exact h

private lemma law_pull {f g : Ω → α} {s : Λ → Ω} (h : SameLaw P f P g)
    (hs : SameLaw Q s P id) : SameLaw Q (fun i => f (s i)) Q (fun i => g (s i)) := by
  intro t
  exact (hs (fun i => t (f i))).trans ((h t).trans (hs (fun i => t (g i))).symm)

private lemma inj_pull {X Y : Ω → G} {s : Λ → Ω} (h : DiffInj P X Y)
    (hm : ∀ i ∈ Q.supp, s i ∈ P.supp) :
    DiffInj Q (fun i => X (s i)) (fun i => Y (s i)) :=
  fun i hi j hj => h _ (hm i hi) _ (hm j hj)

set_option maxHeartbeats 900000 in
lemma Q7.pull {q : Ω → Point G} {s : Λ → Ω} (h : Q7 P q)
    (hs : SameLaw Q s P id) (hm : ∀ i ∈ Q.supp, s i ∈ P.supp) :
    Q7 Q (fun i => q (s i)) := by
  have a0 := ci_pull (s:=s) (Q:=Q) h.ci₁ hs
  have a1 := ci_pull (s:=s) (Q:=Q) h.ci₂ hs
  have a2 := ci_pull (s:=s) (Q:=Q) h.ci₃ hs
  have a3 := law_pull (s:=s) (Q:=Q) h.lawT hs
  have a4 := law_pull (s:=s) (Q:=Q) h.lawAD hs
  have a5 := law_pull (s:=s) (Q:=Q) h.lawBC hs
  have a6 := inj_pull (s:=s) (Q:=Q) h.v₀ hm
  have a7 := inj_pull (s:=s) (Q:=Q) h.v₁ hm
  have a8 := inj_pull (s:=s) (Q:=Q) h.v₂ hm
  have a9 := inj_pull (s:=s) (Q:=Q) h.v₃ hm
  have a10 := inj_pull (s:=s) (Q:=Q) h.v₄ hm
  have a11 := inj_pull (s:=s) (Q:=Q) h.v₅ hm
  have a12 := inj_pull (s:=s) (Q:=Q) h.v₆ hm
  exact ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12⟩

namespace Ext

structure Double (G : Type u) extends Point G where
  w : G

def Double.flip (p : Double G) : Double G :=
  ⟨⟨p.d,p.c,p.b,p.a,p.w⟩,p.t⟩

def rev (z : G × G × G × G) := (z.2.2.2,z.2.2.1,z.2.1,z.1)

structure Q8 (P : FinProb Ω) (q : Ω → Double G) : Prop where
  front : Q7 P (fun i => (q i).toPoint)
  closed : ∀ i ∈ P.supp, ∃ j ∈ P.supp, q j = (q i).flip
  swap : SameLaw P (fun i => (q i).flip) P q
  balance : ent P q = 2 * ent P (fun i => (q i).toPoint) - ent P (fun i => (q i).four)

theorem double_page {q : Ω → Point G} (h : Q7 P q) :
    ∃ (R : FinProb (Ω × Ω)) (r : Ω × Ω → Double G),
      Q8 R r ∧ SameLaw R (fun i => (r i).toPoint) P q := by
  let f i := (q i).four
  have hr : SameLaw P (fun i => rev (f i)) P f := by
    intro g
    exact (h.lawAD (fun p => g (p.1,p.2.2.1,p.2.1,p.2.2.2))).trans (h.lawBC g)
  obtain ⟨R,m⟩ := exists_twin P f rev (fun _ => rfl) hr
  let r (i : Ω × Ω) : Double G := ⟨q i.1,(q i.2).t⟩
  have back (i) (hi : i ∈ R.supp) : (r i).flip.toPoint = q i.2 := by
    have HH (p q : Point G) (e : p.four = rev q.four) :
        (Double.flip ⟨q,p.t⟩).toPoint = p := by
      cases p; cases q
      simp only [Point.four, rev, Prod.mk.injEq] at e
      simp only [Double.flip,e]
    exact HH _ _ (m.mem i hi).2.2
  have L : Q7 R (fun i => (r i).toPoint) :=
    h.pull m.left (fun i hi => (m.mem i hi).1)
  refine ⟨R,r,⟨L,?_,?_,?_⟩,m.left.map q⟩
  · intro i hi
    exact ⟨i.swap,m.swap_closed i hi,(congrArg (fun p => Double.mk p (q i.1).t) (back i hi)).symm⟩
  · intro g
    refine Eq.trans ?_ (m.swap (fun i => g (r i)))
    apply R.avg_congr
    intro i hi
    exact congrArg g (show (r i).flip = r i.swap from congrArg
      (fun p => Double.mk p (q i.1).t) (back i hi))
  · have hf : Factors P f q := fun _ _ _ _ e => congrArg Point.four e
    have e := m.ci hf hf
    have hrq : ent R r = ent R (fun i => (q i.1,q i.2)) := by
      apply ent_eq_of_equiv
      intro i hi j hj
      constructor
      · intro eq
        rw [← back i hi,← back j hj]
        exact Prod.ext (congrArg Double.toPoint eq)
          (congrArg (fun d => d.flip.toPoint) eq)
      · intro eq
        simp only [Prod.mk.injEq] at eq
        simp [r,eq]
    rw [hrq,ent_eq_of_same_law (m.left.map q),ent_eq_of_same_law (m.left.map f)]
    change _ = 2 * ent P q - ent P f
    linarith

end Ext
end Projections.ExactShin
