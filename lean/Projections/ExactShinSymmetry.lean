import Projections.ExactShinForms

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


/-! # Equal-law symmetries of the Q8 observations -/

noncomputable section
namespace Projections.ExactShin.Ext
universe u
variable {Ω G : Type u} [AddCommGroup G] {P : FinProb Ω} {q : Ω → Double G}

namespace Forms

def flip (r : Form) : Form :=
  (r.2.2.2.1,r.2.2.1,r.2.1,r.1,r.2.2.2.2.2,r.2.2.2.2.1)
def page (r : Form) : Form := (r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.1-r.2.1-r.2.2.2.2.1,0)
def ad (r : Form) : Form := (r.2.2.2.1,r.2.1,r.2.2.1,r.1,0,0)
def bc (r : Form) : Form := (r.1,r.2.2.1,r.2.1,r.2.2.2.1,0,0)

theorem orbitFlip (H : Q8 P q) (x : Flat) : H_flat P q x = H_flat P q (x.map flip) := by
  refine (ent_eq_of_same_law (H.swap.map (fun p => x.map (eval p)))).symm.trans ?_
  congr 1
  funext i
  simp only [obs,List.map_map]
  apply List.map_congr_left
  intro r _
  simp [eval,Double.flip,flip]; abel

theorem orbitT (H : Q8 P q) (x : Flat) (hx : x.all (fun r => r.2.2.2.2.2 == 0) = true) :
    H_flat P q x = H_flat P q (x.map page) := by
  let p : Point G → Double G := fun z => ⟨z,0⟩
  have e : obs q x = fun i => x.map (eval (p (q i).toPoint)) := by
    funext i
    apply List.map_congr_left
    intro r hr
    have hz : r.2.2.2.2.2 = 0 := by simpa using List.all_eq_true.mp hx r hr
    simp [eval,p,hz]
  unfold H_flat
  rw [e]
  refine (ent_eq_of_same_law (H.front.lawT.map (fun z => x.map (eval (p z))))).symm.trans ?_
  congr 1
  funext i
  simp only [obs,List.map_map]
  apply List.map_congr_left
  intro r _
  simp [eval,p,Point.page,Point.u',Point.v',page,smul_add,smul_sub,sub_smul]; abel

private def embed (v : G × G × G × G) : Double G := ⟨⟨v.1,v.2.1,v.2.2.1,v.2.2.2,0⟩,0⟩

def isBase (x : Flat) := x.all (fun r => (r.2.2.2.2.1 == 0) && (r.2.2.2.2.2 == 0))

private theorem orbitFour (x : Flat) (hx : isBase x = true)
    (f : Point G → G × G × G × G) (m : Form → Form)
    (hl : SameLaw P (fun i => f (q i).toPoint) P (fun i => (q i).four))
    (hm : ∀ p : Double G, ∀ r, eval (embed (f p.toPoint)) r = eval p (m r)) :
    H_flat P q x = H_flat P q (x.map m) := by
  have e : obs q x = fun i => x.map (eval (embed (q i).four)) := by
    funext i
    apply List.map_congr_left
    intro r hr
    have hz : r.2.2.2.2.1 = 0 ∧ r.2.2.2.2.2 = 0 := by
      unfold isBase at hx
      simpa using List.all_eq_true.mp hx r hr
    simp [Point.four,eval,embed,hz]
  unfold H_flat
  rw [e]
  refine (ent_eq_of_same_law (hl.map (fun p => x.map (eval (embed p))))).symm.trans ?_
  congr 1
  funext i
  simp only [obs,List.map_map]
  exact List.map_congr_left fun r _ => hm _ _

theorem orbitAD (H : Q8 P q) (x : Flat) (hx : isBase x = true) :
    H_flat P q x = H_flat P q (x.map ad) := by
  apply orbitFour x hx Point.ad ad H.front.lawAD
  intro p r; simp [eval,ad,Point.ad,embed]; abel

theorem orbitBC (H : Q8 P q) (x : Flat) (hx : isBase x = true) :
    H_flat P q x = H_flat P q (x.map bc) := by
  apply orbitFour x hx Point.bc bc H.front.lawBC
  intro p r; simp [eval,bc,Point.bc,embed]; abel

end Forms
end Projections.ExactShin.Ext
