import Projections.ExactShinInequalities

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
# Combining the 62 rows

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

set_option maxHeartbeats 10000000 in
private theorem combine
    (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
    h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37
    h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 h49 h50 h51 h52 h53 h54 h55 h56
    h57 h58 h59 h60 h61 h62 h63 h64 h65 h66 : ℝ)
    (empty : h4 = 0)
    (r0 : 0 ≤ h1 + h2 - h4 - h5)
    (r1 : 0 ≤ h1 + h3 - h4 - h6)
    (r2 : 0 ≤ h1 + h3 - h4 - h7)
    (r3 : 0 ≤ h8 + h1 - h4 - h9)
    (r4 : 0 ≤ h2 + h2 - h4 - h10)
    (r5 : 0 ≤ h2 + h3 - h4 - h11)
    (r6 : 0 ≤ h2 + h3 - h4 - h12)
    (r7 : 0 ≤ h13 + h2 - h4 - h14)
    (r8 : 0 ≤ h15 + h2 - h4 - h16)
    (r9 : 0 ≤ h3 + h3 - h4 - h17)
    (r10 : 0 ≤ h18 + h3 - h4 - h19)
    (r11 : 0 ≤ h20 + h21 - h4 - h22)
    (r12 : 0 ≤ h23 + h24 - h1 - h25)
    (r13 : 0 ≤ h6 + h6 - h18 - h26)
    (r14 : 0 ≤ h6 + h6 - h18 - h27)
    (r15 : 0 ≤ h5 + h5 - h20 - h22)
    (r16 : 0 ≤ h27 + h9 - h28 - h29)
    (r17 : 0 ≤ h19 + h11 - h15 - h30)
    (r18 : 0 ≤ h16 + h14 - h0 - h31)
    (r19 : 0 ≤ h32 + h14 - h33 - h34)
    (r20 : 0 ≤ h17 + h17 - h35 - h32)
    (r21 : 0 ≤ h26 + h26 - h24 - h36)
    (r22 : 0 ≤ h37 + h38 - h39 - h40)
    (r23 : 0 ≤ h41 + h42 - h23 - h25)
    (r24 : 0 ≤ h36 + h29 - h30 - h40)
    (r25 : 0 ≤ h21 + h2 - h4 - h43)
    (r26 : 0 ≤ h1 + h35 - h4 - h44)
    (r27 : 0 ≤ h43 + h33 - h21 - h45)
    (r28 : 0 ≤ h12 + h46 - h13 - h47)
    (r29 : 0 ≤ h48 + h22 - h28 - h49)
    (r30 : 0 ≤ h48 + h50 - h28 - h51)
    (r31 : 0 ≤ h52 + h53 - h28 - h51)
    (r32 : 0 ≤ h54 + h55 - h48 - h51)
    (r33 : 0 ≤ h56 + h7 - h8 - h9)
    (r34 : 0 ≤ h57 + h42 - h23 - h25)
    (r35 : 0 ≤ h49 + h58 - h52 - h51)
    (r36 : 0 ≤ h45 + h9 - h43 - h29)
    (r37 : 0 ≤ h43 + h41 - h56 - h57)
    (r38 : 0 ≤ h59 + h25 - h41 - h40)
    (r39 : 0 ≤ h11 + h44 - h15 - h60)
    (r40 : 0 ≤ h9 + h14 - h0 - h54)
    (r41 : 0 ≤ h9 + h39 - h0 - h61)
    (r42 : h59 ≤ h31)
    (r43 : 0 ≤ h31 + h29 - h45 - h40)
    (r44 : 0 ≤ h62 + h61 - h50 - h51)
    (r45 : 0 ≤ h53 + h47 - h46 - h38)
    (r46 : 0 ≤ h38 + h25 - h53 - h40)
    (r47 : 0 ≤ h51 + h51 - h55 - h63)
    (r48 : 0 ≤ h51 + h64 - h62 - h63)
    (r49 : 0 ≤ h38 + h37 - h26 - h64)
    (r50 : 0 ≤ h27 + h42 - h6 - h58)
    (r51 : 0 ≤ h51 + h65 - h66 - h63)
    (r52 : 0 ≤ h34 + h29 - h30 - h65)
    (r53 : h0 + h0 - h1 - h16 = 0)
    (r54 : h16 + h16 - h10 - h36 = 0)
    (r55 : h36 + h36 - h30 - h40 = 0)
    (r56 : 2 * h40 - h36 - h63 = 0)
    (r57 : 0 ≤ poly 3 (h0) (h24) (h24) (h26) (h26) (h53) (h25) (h57) (h42) (h25) (h25))
    (r58 : 0 ≤ poly 3 (h48) (h27) (h53) (h66) (h55) (h38) (h51) (h49) (h58) (h51) (h51))
    (r59 : 0 ≤ poly 38 (h1) (h1) (h8) (h24) (h23) (h7) (h42) (h24) (h28) (h53) (h9))
    (r60 : 0 ≤ poly 1409 (h0) (h0) (h0) (h26) (h26) (h9) (h25) (h16) (h60) (h37) (h30))
    (r61 : 0 ≤ poly 1410 (h0) (h0) (h0) (h26) (h26) (h9) (h25) (h16) (h60) (h37) (h30))
    : 4234893816116 * h0 ≤ 2907405256516 * h1 + 2907305962196 * h2 + 1896556332485 * h3 := by
  unfold poly at r57 r58 r59 r60 r61
  linear_combination
    89364888 * r0 + 758482316228 * r1 + 189462237582 * r2 + 126142080276 * r3 +
    884617478867 * r4 + 379375205446 * r5 + 189593273119 * r6 + 189593273119 * r7 +
    379375205446 * r8 + 178729776 * r9 + 379285840558 * r10 + 44682444 * r11 +
    59477023002 * r12 + 376376776724 * r13 + 2909063834 * r14 + 44682444 * r15 +
    2899134402 * r16 + 379285840558 * r17 + 189409578627 * r18 + 89364888 * r19 +
    89364888 * r20 + 123106945621 * r21 + 44682444 * r22 + 57624898479 * r23 +
    2899134402 * r24 + 44682444 * r25 + 89364888 * r26 + 89364888 * r27 +
    189593273119 * r28 + 89364888 * r29 + 44682444 * r30 + 59576592 * r31 +
    94329604 * r32 + 65914681296 * r33 + 65253670206 * r34 + 59576592 * r35 +
    65959363740 * r36 + 65914681296 * r37 + 123539579775 * r38 + 89364888 * r39 +
    94329604 * r40 + 44682444 * r41 + 123539579775 * r42 + 65869998852 * r43 +
    44682444 * r44 + 189593273119 * r45 + 189374825615 * r46 + 183694492 * r47 +
    44682444 * r48 + 44682444 * r49 + 89364888 * r50 + 89364888 * r51 +
    89364888 * r52 + 1959111219665 * r53 + 884617478867 * r54 + 382363704736 * r55 +
    317741824 * r56 + 220337030 * r57 + 9929432 * r58 + 81388377 * r59 +
    22062 * r60 + 41333 * r61 - 3476373735081 * empty

theorem q8_bound (H : Q8 P q) :
    4234893816116 * H_flat P q z0 ≤ 2907405256516 * H_flat P q z1 + 2907305962196 * H_flat P q z2 + 1896556332485 * H_flat P q z3 := by
  exact combine
    (H_flat P q z0) (H_flat P q z1) (H_flat P q z2) (H_flat P q z3) (H_flat P q z4)
    (H_flat P q z5) (H_flat P q z6) (H_flat P q z7) (H_flat P q z8) (H_flat P q z9)
    (H_flat P q z10) (H_flat P q z11) (H_flat P q z12) (H_flat P q z13) (H_flat P q z14)
    (H_flat P q z15) (H_flat P q z16) (H_flat P q z17) (H_flat P q z18) (H_flat P q z19)
    (H_flat P q z20) (H_flat P q z21) (H_flat P q z22) (H_flat P q z23) (H_flat P q z24)
    (H_flat P q z25) (H_flat P q z26) (H_flat P q z27) (H_flat P q z28) (H_flat P q z29)
    (H_flat P q z30) (H_flat P q z31) (H_flat P q z32) (H_flat P q z33) (H_flat P q z34)
    (H_flat P q z35) (H_flat P q z36) (H_flat P q z37) (H_flat P q z38) (H_flat P q z39)
    (H_flat P q z40) (H_flat P q z41) (H_flat P q z42) (H_flat P q z43) (H_flat P q z44)
    (H_flat P q z45) (H_flat P q z46) (H_flat P q z47) (H_flat P q z48) (H_flat P q z49)
    (H_flat P q z50) (H_flat P q z51) (H_flat P q z52) (H_flat P q z53) (H_flat P q z54)
    (H_flat P q z55) (H_flat P q z56) (H_flat P q z57) (H_flat P q z58) (H_flat P q z59)
    (H_flat P q z60) (H_flat P q z61) (H_flat P q z62) (H_flat P q z63) (H_flat P q z64)
    (H_flat P q z65) (H_flat P q z66)
    (empty_row P q)
    (row0 H) (row1 H) (row2 H) (row3 H) (row4 H) (row5 H) (row6 H)
    (row7 H) (row8 H) (row9 H) (row10 H) (row11 H) (row12 H) (row13 H)
    (row14 H) (row15 H) (row16 H) (row17 H) (row18 H) (row19 H) (row20 H)
    (row21 H) (row22 H) (row23 H) (row24 H) (row25 H) (row26 H) (row27 H)
    (row28 H) (row29 H) (row30 H) (row31 H) (row32 H) (row33 H) (row34 H)
    (row35 H) (row36 H) (row37 H) (row38 H) (row39 H) (row40 H) (row41 H)
    (row42 H) (row43 H) (row44 H) (row45 H) (row46 H) (row47 H) (row48 H)
    (row49 H) (row50 H) (row51 H) (row52 H) (row53 H) (row54 H) (row55 H)
    (row56 H) (row57 H) (row58 H) (row59 H) (row60 H) (row61 H)

theorem certificate (P : FinProb Ω) (X Y : Ω → G) (h : DiffInj P X Y) :
    4234893816116 * ent P (fun i => (X i,Y i)) ≤
      2907405256516 * ent P X + 2907305962196 * ent P Y + 1896556332485 * ent P (fun i => X i + Y i) := by
  obtain ⟨Q,p,F,m⟩ := exists_Q7A P X Y h
  obtain ⟨R,r,H,g⟩ := double_page F
  have law : SameLaw R (fun i => ((r i).a,(r i).b)) P (fun i => (X i,Y i)) := by
    intro t
    exact (g (fun q => t (q.a,q.b))).trans (m t)
  have xy : H_flat R r z0 = ent P (fun i => (X i,Y i)) := by
    refine Eq.trans ?_ (ent_eq_of_same_law law)
    apply ent_eq_of_equiv; intro i _ j _; simp [obs,eval,z0]
  have x : H_flat R r z1 = ent P X := by
    refine Eq.trans ?_ (ent_eq_of_same_law (law.map Prod.fst))
    apply ent_eq_of_equiv; intro i _ j _; simp [obs,eval,z1]
  have y : H_flat R r z2 = ent P Y := by
    refine Eq.trans ?_ (ent_eq_of_same_law (law.map Prod.snd))
    apply ent_eq_of_equiv; intro i _ j _; simp [obs,eval,z2]
  have s : H_flat R r z3 = ent P (fun i => X i + Y i) := by
    refine Eq.trans ?_ (ent_eq_of_same_law (law.map (fun p => p.1+p.2)))
    apply ent_eq_of_equiv; intro i _ j _; simp [obs,eval,z3]
  rw [← xy,← x,← y,← s]
  exact q8_bound H

end Projections.ExactShin.Ext
