import Projections.ExactShinChanges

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


/-!
# The Shannon rows and the five additional inequalities

The exact Q8_4A_not system and four source cuts are due to Nakul Tiruviluamala.
https://github.com/theslyprofessor/opt-certs-2026-12/tree/2c23ad9e8aaf3cea253842fe8b0950d6d6e2f8d3/C_3b_ub_v4
The present proof uses two adjacent cuts in place of the last cut and
drops I(d; a | a+t,c), changing the final bound.
-/

noncomputable section
namespace Projections.ExactShin.Ext
open Projections.ExactShin.Ext.Forms
universe u
variable {Ω G : Type u} [AddCommGroup G] {P : FinProb Ω} {q : Ω → Double G}
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

lemma row0 (H : Q8 P q) :
    0 ≤ H_flat P q z1 + H_flat P q z2 - H_flat P q z4 - H_flat P q z5 := by
  have h : 0 ≤ H_flat P q z67 + H_flat P q z2 - H_flat P q z4 - H_flat P q z5 := by
    exact subRow (P:=P) (q:=q) z67 z2 z4 (span (x := z67) (y := z4) [] rfl) (span (x := z2) (y := z4) [] rfl)
  rw [n67 H] at h
  exact h

lemma row1 (H : Q8 P q) :
    0 ≤ H_flat P q z1 + H_flat P q z3 - H_flat P q z4 - H_flat P q z6 := by
  have h : 0 ≤ H_flat P q z68 + H_flat P q z3 - H_flat P q z4 - H_flat P q z69 := by
    exact subRow (P:=P) (q:=q) z68 z3 z4 (span (x := z68) (y := z4) [] rfl) (span (x := z3) (y := z4) [] rfl)
  rw [n68 H, n69 H] at h
  exact h

lemma row2 (H : Q8 P q) :
    0 ≤ H_flat P q z1 + H_flat P q z3 - H_flat P q z4 - H_flat P q z7 := by
  have h : 0 ≤ H_flat P q z67 + H_flat P q z70 - H_flat P q z4 - H_flat P q z71 := by
    exact subRow (P:=P) (q:=q) z67 z70 z4 (span (x := z67) (y := z4) [] rfl) (span (x := z70) (y := z4) [] rfl)
  rw [n67 H, n70 H, n71 H] at h
  exact h

lemma row3 (H : Q8 P q) :
    0 ≤ H_flat P q z8 + H_flat P q z1 - H_flat P q z4 - H_flat P q z9 := by
  have h : 0 ≤ H_flat P q z8 + H_flat P q z67 - H_flat P q z4 - H_flat P q z72 := by
    exact subRow (P:=P) (q:=q) z8 z67 z4 (span (x := z8) (y := z4) [] rfl) (span (x := z67) (y := z4) [] rfl)
  rw [n67 H, n72 H] at h
  exact h

lemma row4 (H : Q8 P q) :
    0 ≤ H_flat P q z2 + H_flat P q z2 - H_flat P q z4 - H_flat P q z10 := by
  have h : 0 ≤ H_flat P q z73 + H_flat P q z2 - H_flat P q z4 - H_flat P q z74 := by
    exact subRow (P:=P) (q:=q) z73 z2 z4 (span (x := z73) (y := z4) [] rfl) (span (x := z2) (y := z4) [] rfl)
  rw [n73 H, n74 H] at h
  exact h

lemma row5 (H : Q8 P q) :
    0 ≤ H_flat P q z2 + H_flat P q z3 - H_flat P q z4 - H_flat P q z11 := by
  have h : 0 ≤ H_flat P q z73 + H_flat P q z3 - H_flat P q z4 - H_flat P q z75 := by
    exact subRow (P:=P) (q:=q) z73 z3 z4 (span (x := z73) (y := z4) [] rfl) (span (x := z3) (y := z4) [] rfl)
  rw [n73 H, n75 H] at h
  exact h

lemma row6 (H : Q8 P q) :
    0 ≤ H_flat P q z2 + H_flat P q z3 - H_flat P q z4 - H_flat P q z12 := by
  have h : 0 ≤ H_flat P q z76 + H_flat P q z77 - H_flat P q z4 - H_flat P q z78 := by
    exact subRow (P:=P) (q:=q) z76 z77 z4 (span (x := z76) (y := z4) [] rfl) (span (x := z77) (y := z4) [] rfl)
  rw [n76 H, n77 H, n78 H] at h
  exact h

lemma row7 (H : Q8 P q) :
    0 ≤ H_flat P q z13 + H_flat P q z2 - H_flat P q z4 - H_flat P q z14 := by
  have h : 0 ≤ H_flat P q z13 + H_flat P q z2 - H_flat P q z4 - H_flat P q z79 := by
    exact subRow (P:=P) (q:=q) z13 z2 z4 (span (x := z13) (y := z4) [] rfl) (span (x := z2) (y := z4) [] rfl)
  rw [n79 H] at h
  exact h

lemma row8 (H : Q8 P q) :
    0 ≤ H_flat P q z15 + H_flat P q z2 - H_flat P q z4 - H_flat P q z16 := by
  have h : 0 ≤ H_flat P q z15 + H_flat P q z2 - H_flat P q z4 - H_flat P q z80 := by
    exact subRow (P:=P) (q:=q) z15 z2 z4 (span (x := z15) (y := z4) [] rfl) (span (x := z2) (y := z4) [] rfl)
  rw [n80 H] at h
  exact h

lemma row9 (H : Q8 P q) :
    0 ≤ H_flat P q z3 + H_flat P q z3 - H_flat P q z4 - H_flat P q z17 := by
  have h : 0 ≤ H_flat P q z81 + H_flat P q z77 - H_flat P q z4 - H_flat P q z17 := by
    exact subRow (P:=P) (q:=q) z81 z77 z4 (span (x := z81) (y := z4) [] rfl) (span (x := z77) (y := z4) [] rfl)
  rw [n81 H, n77 H] at h
  exact h

lemma row10 (H : Q8 P q) :
    0 ≤ H_flat P q z18 + H_flat P q z3 - H_flat P q z4 - H_flat P q z19 := by
  have h : 0 ≤ H_flat P q z18 + H_flat P q z70 - H_flat P q z4 - H_flat P q z82 := by
    exact subRow (P:=P) (q:=q) z18 z70 z4 (span (x := z18) (y := z4) [] rfl) (span (x := z70) (y := z4) [] rfl)
  rw [n70 H, n82 H] at h
  exact h

lemma row11 (H : Q8 P q) :
    0 ≤ H_flat P q z20 + H_flat P q z21 - H_flat P q z4 - H_flat P q z22 := by
  have h : 0 ≤ H_flat P q z20 + H_flat P q z21 - H_flat P q z4 - H_flat P q z83 := by
    exact subRow (P:=P) (q:=q) z20 z21 z4 (span (x := z20) (y := z4) [] rfl) (span (x := z21) (y := z4) [] rfl)
  rw [n83 H] at h
  exact h

lemma row12 (H : Q8 P q) :
    0 ≤ H_flat P q z23 + H_flat P q z24 - H_flat P q z1 - H_flat P q z25 := by
  have h : 0 ≤ H_flat P q z23 + H_flat P q z24 - H_flat P q z68 - H_flat P q z84 := by
    exact subRow (P:=P) (q:=q) z23 z24 z68 (span (x := z23) (y := z68) [[0,1]] rfl) (span (x := z24) (y := z68) [[0,1]] rfl)
  rw [n68 H, n84 H] at h
  exact h

lemma row13 (H : Q8 P q) :
    0 ≤ H_flat P q z6 + H_flat P q z6 - H_flat P q z18 - H_flat P q z26 := by
  have h : 0 ≤ H_flat P q z6 + H_flat P q z85 - H_flat P q z18 - H_flat P q z86 := by
    exact subRow (P:=P) (q:=q) z6 z85 z18 (span (x := z6) (y := z18) [[1,1]] rfl) (span (x := z85) (y := z18) [[1,1]] rfl)
  rw [n85 H, n86 H] at h
  exact h

lemma row14 (H : Q8 P q) :
    0 ≤ H_flat P q z6 + H_flat P q z6 - H_flat P q z18 - H_flat P q z27 := by
  have h : 0 ≤ H_flat P q z87 + H_flat P q z85 - H_flat P q z18 - H_flat P q z88 := by
    exact subRow (P:=P) (q:=q) z87 z85 z18 (span (x := z87) (y := z18) [[1,1]] rfl) (span (x := z85) (y := z18) [[1,1]] rfl)
  rw [n87 H, n85 H, n88 H] at h
  exact h

lemma row15 (H : Q8 P q) :
    0 ≤ H_flat P q z5 + H_flat P q z5 - H_flat P q z20 - H_flat P q z22 := by
  have h : 0 ≤ H_flat P q z5 + H_flat P q z89 - H_flat P q z20 - H_flat P q z90 := by
    exact subRow (P:=P) (q:=q) z5 z89 z20 (span (x := z5) (y := z20) [[1,-1]] rfl) (span (x := z89) (y := z20) [[1,-1]] rfl)
  rw [n89 H, n90 H] at h
  exact h

lemma row16 (H : Q8 P q) :
    0 ≤ H_flat P q z27 + H_flat P q z9 - H_flat P q z28 - H_flat P q z29 := by
  have h : 0 ≤ H_flat P q z27 + H_flat P q z9 - H_flat P q z28 - H_flat P q z91 := by
    exact subRow (P:=P) (q:=q) z27 z9 z28 (span (x := z27) (y := z28) [[1,0,0],[0,0,1]] rfl) (span (x := z9) (y := z28) [[1,0,0],[0,0,1]] rfl)
  rw [n91 H] at h
  exact h

lemma row17 (H : Q8 P q) :
    0 ≤ H_flat P q z19 + H_flat P q z11 - H_flat P q z15 - H_flat P q z30 := by
  have h : 0 ≤ H_flat P q z92 + H_flat P q z11 - H_flat P q z15 - H_flat P q z93 := by
    exact subRow (P:=P) (q:=q) z92 z11 z15 (span (x := z92) (y := z15) [[1,-1]] rfl) (span (x := z11) (y := z15) [[1,-1]] rfl)
  rw [n92 H, n93 H] at h
  exact h

lemma row18 (H : Q8 P q) :
    0 ≤ H_flat P q z16 + H_flat P q z14 - H_flat P q z0 - H_flat P q z31 := by
  have h : 0 ≤ H_flat P q z94 + H_flat P q z14 - H_flat P q z95 - H_flat P q z96 := by
    exact subRow (P:=P) (q:=q) z94 z14 z95 (span (x := z94) (y := z95) [[1,0,0],[0,0,1]] rfl) (span (x := z14) (y := z95) [[1,0,-1],[0,1,0]] rfl)
  rw [n94 H, n95 H, n96 H] at h
  exact h

lemma row19 (H : Q8 P q) :
    0 ≤ H_flat P q z32 + H_flat P q z14 - H_flat P q z33 - H_flat P q z34 := by
  have h : 0 ≤ H_flat P q z32 + H_flat P q z14 - H_flat P q z33 - H_flat P q z97 := by
    exact subRow (P:=P) (q:=q) z32 z14 z33 (span (x := z32) (y := z33) [[0,1,0],[0,0,1]] rfl) (span (x := z14) (y := z33) [[1,1,0],[0,0,1]] rfl)
  rw [n97 H] at h
  exact h

lemma row20 (H : Q8 P q) :
    0 ≤ H_flat P q z17 + H_flat P q z17 - H_flat P q z35 - H_flat P q z32 := by
  have h : 0 ≤ H_flat P q z17 + H_flat P q z98 - H_flat P q z35 - H_flat P q z99 := by
    exact subRow (P:=P) (q:=q) z17 z98 z35 (span (x := z17) (y := z35) [[1,-1]] rfl) (span (x := z98) (y := z35) [[1,-1]] rfl)
  rw [n98 H, n99 H] at h
  exact h

lemma row21 (H : Q8 P q) :
    0 ≤ H_flat P q z26 + H_flat P q z26 - H_flat P q z24 - H_flat P q z36 := by
  have h : 0 ≤ H_flat P q z100 + H_flat P q z26 - H_flat P q z101 - H_flat P q z102 := by
    exact subRow (P:=P) (q:=q) z100 z26 z101 (span (x := z100) (y := z101) [[1,0,0],[0,0,1]] rfl) (span (x := z26) (y := z101) [[1,0,0],[0,0,1]] rfl)
  rw [n100 H, n101 H, n102 H] at h
  exact h

lemma row22 (H : Q8 P q) :
    0 ≤ H_flat P q z37 + H_flat P q z38 - H_flat P q z39 - H_flat P q z40 := by
  have h : 0 ≤ H_flat P q z37 + H_flat P q z38 - H_flat P q z39 - H_flat P q z103 := by
    exact subRow (P:=P) (q:=q) z37 z38 z39 (span (x := z37) (y := z39) [[1,0,0,0],[0,1,0,0],[0,0,0,1]] rfl) (span (x := z38) (y := z39) [[1,0,0,0],[0,1,0,-1],[0,0,1,0]] rfl)
  rw [n103 H] at h
  exact h

lemma row23 (H : Q8 P q) :
    0 ≤ H_flat P q z41 + H_flat P q z42 - H_flat P q z23 - H_flat P q z25 := by
  have h : 0 ≤ H_flat P q z41 + H_flat P q z42 - H_flat P q z104 - H_flat P q z105 := by
    exact subRow (P:=P) (q:=q) z41 z42 z104 (span (x := z41) (y := z104) [[1,0,-1],[0,1,0]] rfl) (span (x := z42) (y := z104) [[0,1,0],[0,0,1]] rfl)
  rw [n104 H, n105 H] at h
  exact h

lemma row24 (H : Q8 P q) :
    0 ≤ H_flat P q z36 + H_flat P q z29 - H_flat P q z30 - H_flat P q z40 := by
  have h : 0 ≤ H_flat P q z106 + H_flat P q z29 - H_flat P q z107 - H_flat P q z108 := by
    exact subRow (P:=P) (q:=q) z106 z29 z107 (span (x := z106) (y := z107) [[1,0,0,0],[0,1,0,1],[0,0,1,0]] rfl) (span (x := z29) (y := z107) [[1,0,0,1],[0,1,0,-1],[0,0,1,0]] rfl)
  rw [n106 H, n107 H, n108 H] at h
  exact h

lemma row25 (H : Q8 P q) :
    0 ≤ H_flat P q z21 + H_flat P q z2 - H_flat P q z4 - H_flat P q z43 := by
  have h : 0 ≤ H_flat P q z109 + H_flat P q z2 - H_flat P q z4 - H_flat P q z110 := by
    exact subRow (P:=P) (q:=q) z109 z2 z4 (span (x := z109) (y := z4) [] rfl) (span (x := z2) (y := z4) [] rfl)
  rw [n109 H, n110 H] at h
  exact h

lemma row26 (H : Q8 P q) :
    0 ≤ H_flat P q z1 + H_flat P q z35 - H_flat P q z4 - H_flat P q z44 := by
  have h : 0 ≤ H_flat P q z68 + H_flat P q z111 - H_flat P q z4 - H_flat P q z112 := by
    exact subRow (P:=P) (q:=q) z68 z111 z4 (span (x := z68) (y := z4) [] rfl) (span (x := z111) (y := z4) [] rfl)
  rw [n68 H, n111 H, n112 H] at h
  exact h

lemma row27 (H : Q8 P q) :
    0 ≤ H_flat P q z43 + H_flat P q z33 - H_flat P q z21 - H_flat P q z45 := by
  have h : 0 ≤ H_flat P q z43 + H_flat P q z113 - H_flat P q z109 - H_flat P q z114 := by
    exact subRow (P:=P) (q:=q) z43 z113 z109 (span (x := z43) (y := z109) [[0,1]] rfl) (span (x := z113) (y := z109) [[0,1]] rfl)
  rw [n113 H, n109 H, n114 H] at h
  exact h

lemma row28 (H : Q8 P q) :
    0 ≤ H_flat P q z12 + H_flat P q z46 - H_flat P q z13 - H_flat P q z47 := by
  have h : 0 ≤ H_flat P q z115 + H_flat P q z46 - H_flat P q z116 - H_flat P q z117 := by
    exact subRow (P:=P) (q:=q) z115 z46 z116 (span (x := z115) (y := z116) [[0,1]] rfl) (span (x := z46) (y := z116) [[0,1]] rfl)
  rw [n115 H, n116 H, n117 H] at h
  exact h

lemma row29 (H : Q8 P q) :
    0 ≤ H_flat P q z48 + H_flat P q z22 - H_flat P q z28 - H_flat P q z49 := by
  have h : 0 ≤ H_flat P q z48 + H_flat P q z118 - H_flat P q z119 - H_flat P q z120 := by
    exact subRow (P:=P) (q:=q) z48 z118 z119 (span (x := z48) (y := z119) [[1,0,0],[0,0,1]] rfl) (span (x := z118) (y := z119) [[0,1,0],[0,0,1]] rfl)
  rw [n118 H, n119 H, n120 H] at h
  exact h

lemma row30 (H : Q8 P q) :
    0 ≤ H_flat P q z48 + H_flat P q z50 - H_flat P q z28 - H_flat P q z51 := by
  have h : 0 ≤ H_flat P q z48 + H_flat P q z50 - H_flat P q z119 - H_flat P q z121 := by
    exact subRow (P:=P) (q:=q) z48 z50 z119 (span (x := z48) (y := z119) [[1,0,0],[0,0,1]] rfl) (span (x := z50) (y := z119) [[0,1,0],[0,0,1]] rfl)
  rw [n119 H, n121 H] at h
  exact h

lemma row31 (H : Q8 P q) :
    0 ≤ H_flat P q z52 + H_flat P q z53 - H_flat P q z28 - H_flat P q z51 := by
  have h : 0 ≤ H_flat P q z52 + H_flat P q z53 - H_flat P q z119 - H_flat P q z122 := by
    exact subRow (P:=P) (q:=q) z52 z53 z119 (span (x := z52) (y := z119) [[0,1,0],[0,0,1]] rfl) (span (x := z53) (y := z119) [[0,1,0],[0,0,1]] rfl)
  rw [n119 H, n122 H] at h
  exact h

lemma row32 (H : Q8 P q) :
    0 ≤ H_flat P q z54 + H_flat P q z55 - H_flat P q z48 - H_flat P q z51 := by
  have h : 0 ≤ H_flat P q z54 + H_flat P q z55 - H_flat P q z48 - H_flat P q z123 := by
    exact subRow (P:=P) (q:=q) z54 z55 z48 (span (x := z54) (y := z48) [[0,1,0,0],[0,0,1,0],[0,0,0,1]] rfl) (span (x := z55) (y := z48) [[0,1,0,0],[0,0,1,0],[0,0,0,1]] rfl)
  rw [n123 H] at h
  exact h

lemma row33 (H : Q8 P q) :
    0 ≤ H_flat P q z56 + H_flat P q z7 - H_flat P q z8 - H_flat P q z9 := by
  have h : 0 ≤ H_flat P q z56 + H_flat P q z7 - H_flat P q z124 - H_flat P q z125 := by
    exact subRow (P:=P) (q:=q) z56 z7 z124 (span (x := z56) (y := z124) [[1,-1]] rfl) (span (x := z7) (y := z124) [[0,1]] rfl)
  rw [n124 H, n125 H] at h
  exact h

lemma row34 (H : Q8 P q) :
    0 ≤ H_flat P q z57 + H_flat P q z42 - H_flat P q z23 - H_flat P q z25 := by
  have h : 0 ≤ H_flat P q z57 + H_flat P q z42 - H_flat P q z104 - H_flat P q z126 := by
    exact subRow (P:=P) (q:=q) z57 z42 z104 (span (x := z57) (y := z104) [[1,0,-1],[0,1,0]] rfl) (span (x := z42) (y := z104) [[0,1,0],[0,0,1]] rfl)
  rw [n104 H, n126 H] at h
  exact h

lemma row35 (H : Q8 P q) :
    0 ≤ H_flat P q z49 + H_flat P q z58 - H_flat P q z52 - H_flat P q z51 := by
  have h : 0 ≤ H_flat P q z49 + H_flat P q z58 - H_flat P q z52 - H_flat P q z127 := by
    exact subRow (P:=P) (q:=q) z49 z58 z52 (span (x := z49) (y := z52) [[1,0,-1,0],[0,1,0,0],[0,0,0,1]] rfl) (span (x := z58) (y := z52) [[0,1,0,0],[0,0,1,0],[0,0,0,1]] rfl)
  rw [n127 H] at h
  exact h

lemma row36 (H : Q8 P q) :
    0 ≤ H_flat P q z45 + H_flat P q z9 - H_flat P q z43 - H_flat P q z29 := by
  have h : 0 ≤ H_flat P q z128 + H_flat P q z9 - H_flat P q z129 - H_flat P q z130 := by
    exact subRow (P:=P) (q:=q) z128 z9 z129 (span (x := z128) (y := z129) [[0,1,0],[0,0,1]] rfl) (span (x := z9) (y := z129) [[0,1,0],[0,0,1]] rfl)
  rw [n128 H, n129 H, n130 H] at h
  exact h

lemma row37 (H : Q8 P q) :
    0 ≤ H_flat P q z43 + H_flat P q z41 - H_flat P q z56 - H_flat P q z57 := by
  have h : 0 ≤ H_flat P q z129 + H_flat P q z41 - H_flat P q z56 - H_flat P q z131 := by
    exact subRow (P:=P) (q:=q) z129 z41 z56 (span (x := z129) (y := z56) [[1,1],[0,2]] rfl) (span (x := z41) (y := z56) [[1,0,0],[0,0,1]] rfl)
  rw [n129 H, n131 H] at h
  exact h

lemma row38 (H : Q8 P q) :
    0 ≤ H_flat P q z59 + H_flat P q z25 - H_flat P q z41 - H_flat P q z40 := by
  have h : 0 ≤ H_flat P q z59 + H_flat P q z25 - H_flat P q z41 - H_flat P q z132 := by
    exact subRow (P:=P) (q:=q) z59 z25 z41 (span (x := z59) (y := z41) [[0,1,0,0],[0,0,1,0],[0,0,0,1]] rfl) (span (x := z25) (y := z41) [[0,1,0,1],[0,0,1,0],[0,0,0,2]] rfl)
  rw [n132 H] at h
  exact h

lemma row39 (H : Q8 P q) :
    0 ≤ H_flat P q z11 + H_flat P q z44 - H_flat P q z15 - H_flat P q z60 := by
  have h : 0 ≤ H_flat P q z133 + H_flat P q z134 - H_flat P q z135 - H_flat P q z136 := by
    exact subRow (P:=P) (q:=q) z133 z134 z135 (span (x := z133) (y := z135) [[1,-1]] rfl) (span (x := z134) (y := z135) [[0,1]] rfl)
  rw [n133 H, n134 H, n135 H, n136 H] at h
  exact h

lemma row40 (H : Q8 P q) :
    0 ≤ H_flat P q z9 + H_flat P q z14 - H_flat P q z0 - H_flat P q z54 := by
  have h : 0 ≤ H_flat P q z137 + H_flat P q z14 - H_flat P q z138 - H_flat P q z139 := by
    exact subRow (P:=P) (q:=q) z137 z14 z138 (span (x := z137) (y := z138) [[1,0,0],[0,1,0]] rfl) (span (x := z14) (y := z138) [[1,0,0],[0,1,0]] rfl)
  rw [n137 H, n138 H, n139 H] at h
  exact h

lemma row41 (H : Q8 P q) :
    0 ≤ H_flat P q z9 + H_flat P q z39 - H_flat P q z0 - H_flat P q z61 := by
  have h : 0 ≤ H_flat P q z137 + H_flat P q z140 - H_flat P q z138 - H_flat P q z141 := by
    exact subRow (P:=P) (q:=q) z137 z140 z138 (span (x := z137) (y := z138) [[1,0,0],[0,1,0]] rfl) (span (x := z140) (y := z138) [[0,1,0],[0,0,1]] rfl)
  rw [n137 H, n140 H, n138 H, n141 H] at h
  exact h

lemma row42 (_H : Q8 P q) :
    H_flat P q z59 ≤ H_flat P q z31 := by
  have h : H_flat P q z59 ≤ H_flat P q z31 := by
    exact ent_le_of_factor (P:=P) (g:=obs q z31) (f:=obs q z59) (span (x := z31) (y := z59) [[1,0,0,0],[0,1,0,1],[0,0,1,0],[0,0,0,2]] rfl)
  exact h

lemma row43 (H : Q8 P q) :
    0 ≤ H_flat P q z31 + H_flat P q z29 - H_flat P q z45 - H_flat P q z40 := by
  have h : 0 ≤ H_flat P q z31 + H_flat P q z29 - H_flat P q z128 - H_flat P q z142 := by
    exact subRow (P:=P) (q:=q) z31 z29 z128 (span (x := z31) (y := z128) [[1,0,1,0],[0,1,0,0],[0,0,0,1]] rfl) (span (x := z29) (y := z128) [[0,1,0,0],[0,0,1,0],[0,0,0,1]] rfl)
  rw [n128 H, n142 H] at h
  exact h

lemma row44 (H : Q8 P q) :
    0 ≤ H_flat P q z62 + H_flat P q z61 - H_flat P q z50 - H_flat P q z51 := by
  have h : 0 ≤ H_flat P q z62 + H_flat P q z61 - H_flat P q z50 - H_flat P q z143 := by
    exact subRow (P:=P) (q:=q) z62 z61 z50 (span (x := z62) (y := z50) [[1,-1,0,0],[0,0,1,0],[0,0,0,1]] rfl) (span (x := z61) (y := z50) [[1,-1,0,0],[0,0,1,0],[0,0,0,1]] rfl)
  rw [n143 H] at h
  exact h

lemma row45 (H : Q8 P q) :
    0 ≤ H_flat P q z53 + H_flat P q z47 - H_flat P q z46 - H_flat P q z38 := by
  have h : 0 ≤ H_flat P q z53 + H_flat P q z144 - H_flat P q z145 - H_flat P q z146 := by
    exact subRow (P:=P) (q:=q) z53 z144 z145 (span (x := z53) (y := z145) [[1,0,-1],[0,1,0]] rfl) (span (x := z144) (y := z145) [[1,0,0],[0,0,1]] rfl)
  rw [n144 H, n145 H, n146 H] at h
  exact h

lemma row46 (H : Q8 P q) :
    0 ≤ H_flat P q z38 + H_flat P q z25 - H_flat P q z53 - H_flat P q z40 := by
  have h : 0 ≤ H_flat P q z147 + H_flat P q z148 - H_flat P q z53 - H_flat P q z149 := by
    exact subRow (P:=P) (q:=q) z147 z148 z53 (span (x := z147) (y := z53) [[1,0,0,0],[0,0,1,0],[0,0,0,1]] rfl) (span (x := z148) (y := z53) [[1,0,0,0],[0,0,1,0],[0,0,0,1]] rfl)
  rw [n147 H, n148 H, n149 H] at h
  exact h

lemma row47 (H : Q8 P q) :
    0 ≤ H_flat P q z51 + H_flat P q z51 - H_flat P q z55 - H_flat P q z63 := by
  have h : 0 ≤ H_flat P q z150 + H_flat P q z51 - H_flat P q z55 - H_flat P q z151 := by
    exact subRow (P:=P) (q:=q) z150 z51 z55 (span (x := z150) (y := z55) [[1,0,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] rfl) (span (x := z51) (y := z55) [[1,0,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] rfl)
  rw [n150 H, n151 H] at h
  exact h

lemma row48 (H : Q8 P q) :
    0 ≤ H_flat P q z51 + H_flat P q z64 - H_flat P q z62 - H_flat P q z63 := by
  have h : 0 ≤ H_flat P q z150 + H_flat P q z64 - H_flat P q z152 - H_flat P q z153 := by
    exact subRow (P:=P) (q:=q) z150 z64 z152 (span (x := z150) (y := z152) [[1,0,0,0,0],[0,1,0,0,-1],[0,0,1,0,0],[0,0,0,1,0]] rfl) (span (x := z64) (y := z152) [[1,0,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] rfl)
  rw [n150 H, n152 H, n153 H] at h
  exact h

lemma row49 (H : Q8 P q) :
    0 ≤ H_flat P q z38 + H_flat P q z37 - H_flat P q z26 - H_flat P q z64 := by
  have h : 0 ≤ H_flat P q z147 + H_flat P q z37 - H_flat P q z100 - H_flat P q z154 := by
    exact subRow (P:=P) (q:=q) z147 z37 z100 (span (x := z147) (y := z100) [[1,0,0,0],[0,1,0,0],[0,0,1,0]] rfl) (span (x := z37) (y := z100) [[1,0,0,0],[0,0,1,0],[0,0,0,1]] rfl)
  rw [n147 H, n100 H, n154 H] at h
  exact h

lemma row50 (H : Q8 P q) :
    0 ≤ H_flat P q z27 + H_flat P q z42 - H_flat P q z6 - H_flat P q z58 := by
  have h : 0 ≤ H_flat P q z27 + H_flat P q z155 - H_flat P q z85 - H_flat P q z156 := by
    exact subRow (P:=P) (q:=q) z27 z155 z85 (span (x := z27) (y := z85) [[1,0,0],[0,1,0]] rfl) (span (x := z155) (y := z85) [[1,0,0],[0,1,1]] rfl)
  rw [n155 H, n85 H, n156 H] at h
  exact h

lemma row51 (H : Q8 P q) :
    0 ≤ H_flat P q z51 + H_flat P q z65 - H_flat P q z66 - H_flat P q z63 := by
  have h : 0 ≤ H_flat P q z51 + H_flat P q z65 - H_flat P q z66 - H_flat P q z157 := by
    exact subRow (P:=P) (q:=q) z51 z65 z66 (span (x := z51) (y := z66) [[1,0,0,0,0],[0,1,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] rfl) (span (x := z65) (y := z66) [[1,0,0,0,0],[0,1,0,0,0],[0,0,0,1,0],[0,0,0,0,1]] rfl)
  rw [n157 H] at h
  exact h

lemma row52 (H : Q8 P q) :
    0 ≤ H_flat P q z34 + H_flat P q z29 - H_flat P q z30 - H_flat P q z65 := by
  have h : 0 ≤ H_flat P q z158 + H_flat P q z29 - H_flat P q z159 - H_flat P q z160 := by
    exact subRow (P:=P) (q:=q) z158 z29 z159 (span (x := z158) (y := z159) [[1,0,0,0],[0,1,0,0],[0,0,1,0]] rfl) (span (x := z29) (y := z159) [[1,0,0,0],[0,1,0,0],[0,0,1,0]] rfl)
  rw [n158 H, n159 H, n160 H] at h
  exact h

lemma row53 (H : Q8 P q) :
    H_flat P q z0 + H_flat P q z0 - H_flat P q z1 - H_flat P q z16 = 0 := by
  have h : H_flat P q z0 + H_flat P q z161 - H_flat P q z1 - H_flat P q z162 = 0 := by
    simp only [z0, z161, z1, z162]
    apply cRow H.front.ci₁ _ _ _ <;> intro i j <;>
      simp [obs,eval]
  rw [n161 H, n162 H] at h
  exact h

lemma row54 (H : Q8 P q) :
    H_flat P q z16 + H_flat P q z16 - H_flat P q z10 - H_flat P q z36 = 0 := by
  have h : H_flat P q z16 + H_flat P q z163 - H_flat P q z10 - H_flat P q z164 = 0 := by
    simp only [z16, z163, z10, z164]
    apply cRow H.front.ci₂ _ _ _ <;> intro i j <;>
      simp [obs,eval]
  rw [n163 H, n164 H] at h
  exact h

lemma row55 (H : Q8 P q) :
    H_flat P q z36 + H_flat P q z36 - H_flat P q z30 - H_flat P q z40 = 0 := by
  have h : H_flat P q z36 + H_flat P q z106 - H_flat P q z30 - H_flat P q z165 = 0 := by
    simp only [z36, z106, z30, z165]
    apply cRow H.front.ci₃ _ _ _ <;> intro i j <;>
      simp [obs,eval,Point.four,Point.sum,Point.u',Point.v',sub_eq_add_neg]
  rw [n106 H, n165 H] at h
  exact h

lemma row56 (H : Q8 P q) :
    2 * H_flat P q z40 - H_flat P q z36 - H_flat P q z63 = 0 := by
  have h : 2 * H_flat P q z40 - H_flat P q z36 - H_flat P q z63 = 0 := by
    exact balanceRow H
  exact h

lemma row57 (H : Q8 P q) :
    0 ≤ poly 3 (H_flat P q z0) (H_flat P q z24) (H_flat P q z24) (H_flat P q z26) (H_flat P q z26) (H_flat P q z53) (H_flat P q z25) (H_flat P q z57) (H_flat P q z42) (H_flat P q z25) (H_flat P q z25) := by
  have h : 0 ≤ poly 3 (H_flat P q z166) (H_flat P q z101) (H_flat P q z24) (H_flat P q z167) (H_flat P q z168) (H_flat P q z169) (H_flat P q z170) (H_flat P q z171) (H_flat P q z172) (H_flat P q z173) (H_flat P q z174) := by
    exact cutRow (P:=P) (q:=q) z166 z101 z24 z8 3 (by decide)
  rw [n166 H, n101 H, n167 H, n168 H, n169 H, n170 H, n171 H, n172 H, n173 H, n174 H] at h
  exact h

lemma row58 (H : Q8 P q) :
    0 ≤ poly 3 (H_flat P q z48) (H_flat P q z27) (H_flat P q z53) (H_flat P q z66) (H_flat P q z55) (H_flat P q z38) (H_flat P q z51) (H_flat P q z49) (H_flat P q z58) (H_flat P q z51) (H_flat P q z51) := by
  have h : 0 ≤ poly 3 (H_flat P q z48) (H_flat P q z175) (H_flat P q z53) (H_flat P q z176) (H_flat P q z177) (H_flat P q z178) (H_flat P q z179) (H_flat P q z180) (H_flat P q z181) (H_flat P q z182) (H_flat P q z183) := by
    exact cutRow (P:=P) (q:=q) z48 z175 z53 z52 3 (by decide)
  rw [n175 H, n176 H, n177 H, n178 H, n179 H, n180 H, n181 H, n182 H, n183 H] at h
  exact h

lemma row59 (H : Q8 P q) :
    0 ≤ poly 38 (H_flat P q z1) (H_flat P q z1) (H_flat P q z8) (H_flat P q z24) (H_flat P q z23) (H_flat P q z7) (H_flat P q z42) (H_flat P q z24) (H_flat P q z28) (H_flat P q z53) (H_flat P q z9) := by
  have h : 0 ≤ poly 38 (H_flat P q z68) (H_flat P q z1) (H_flat P q z8) (H_flat P q z184) (H_flat P q z185) (H_flat P q z186) (H_flat P q z187) (H_flat P q z188) (H_flat P q z189) (H_flat P q z190) (H_flat P q z72) := by
    exact cutRow (P:=P) (q:=q) z68 z1 z8 z67 38 (by decide)
  rw [n68 H, n184 H, n185 H, n186 H, n187 H, n188 H, n189 H, n190 H, n72 H] at h
  exact h

lemma row60 (H : Q8 P q) :
    0 ≤ poly 1409 (H_flat P q z0) (H_flat P q z0) (H_flat P q z0) (H_flat P q z26) (H_flat P q z26) (H_flat P q z9) (H_flat P q z25) (H_flat P q z16) (H_flat P q z60) (H_flat P q z37) (H_flat P q z30) := by
  have h : 0 ≤ poly 1409 (H_flat P q z166) (H_flat P q z161) (H_flat P q z191) (H_flat P q z192) (H_flat P q z193) (H_flat P q z194) (H_flat P q z195) (H_flat P q z196) (H_flat P q z197) (H_flat P q z198) (H_flat P q z199) := by
    exact cutRow (P:=P) (q:=q) z166 z161 z191 z135 1409 (by decide)
  rw [n166 H, n161 H, n191 H, n192 H, n193 H, n194 H, n195 H, n196 H, n197 H, n198 H, n199 H] at h
  exact h

lemma row61 (H : Q8 P q) :
    0 ≤ poly 1410 (H_flat P q z0) (H_flat P q z0) (H_flat P q z0) (H_flat P q z26) (H_flat P q z26) (H_flat P q z9) (H_flat P q z25) (H_flat P q z16) (H_flat P q z60) (H_flat P q z37) (H_flat P q z30) := by
  have h : 0 ≤ poly 1410 (H_flat P q z166) (H_flat P q z161) (H_flat P q z191) (H_flat P q z192) (H_flat P q z193) (H_flat P q z194) (H_flat P q z195) (H_flat P q z196) (H_flat P q z197) (H_flat P q z198) (H_flat P q z199) := by
    exact cutRow (P:=P) (q:=q) z166 z161 z191 z135 1410 (by decide)
  rw [n166 H, n161 H, n191 H, n192 H, n193 H, n194 H, n195 H, n196 H, n197 H, n198 H, n199 H] at h
  exact h


end Projections.ExactShin.Ext
