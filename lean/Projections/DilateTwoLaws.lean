import Projections.DilateAnchorSharp

namespace Projections.Dilate.Anchor

open Projections.Dilate.Dist Projections.Dilate.Many

variable {G : Type} [AddCommGroup G]

private theorem mixed_price (P Q : Dist G) {l : Terms G}
    (hl : ∀ z ∈ l, z.2 = P ∨ z.2 = Q) :
    cost P l + cost Q l ≤ 4*l.length*d P Q := by
  induction l with
  | nil => simp [cost, fee]
  | cons z l ih =>
    have h := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hz : d P z.2 + d Q z.2 ≤ 4*d P Q := by
      rcases hl z List.mem_cons_self with e|e
      · rw [e, d_comm Q]
        linarith only [self_d P Q]
      · rw [e, d_comm P]
        linarith only [self_d Q P]
    rw [List.length_cons, Nat.cast_succ]
    change d P z.2 + cost P l + (d Q z.2 + cost Q l) ≤ _
    linarith only [h, hz]

/-- Each summand independently uses either law. Here the entropy charge uses X+Y. -/
theorem mixed_plus (m : Bool) (P Q : Dist G) {l : Terms G} {r : ℕ}
    (hr : small r l) (hl : ∀ z ∈ l, z.2 = P ∨ z.2 = Q) :
    (Many.mix (point 0) l).H ≤ M P Q + (C m l.length r + 12*l.length) * D m P Q := by
  have h (B : Dist G) : (Many.mix (point 0) l).H ≤ (Many.mix B l).H := by
    simpa only [← mix_left, cv_zero] using H_cv_right B (Many.mix (point 0) l)
  have hu := C_spec m P Q rfl hr
  have hd := mul_le_mul_of_nonneg_left (d_le_D m P Q) (Nat.cast_nonneg l.length : (0:ℝ) ≤ l.length)
  unfold value gain price at hu
  unfold M
  linarith only [hu, hd, h P, h Q, mixed_price P Q hl]

/-- Negate the second law and its coefficients together, preserving the sum in law.
This works also when P = Q and when the group has torsion. -/
private theorem reflect_terms (P Q : Dist G) {l : Terms G} {r : ℕ}
    (hr : small r l) (hl : ∀ z ∈ l, z.2 = P ∨ z.2 = Q) :
    ∃ t : Terms G, t.length = l.length ∧ small r t ∧
      (∀ z ∈ t, z.2 = P ∨ z.2 = Q.sc (-1)) ∧ Many.mix (point 0) t = Many.mix (point 0) l := by
  induction l with
  | nil => exact ⟨[], rfl, hr, by simp, rfl⟩
  | cons z l ih =>
    obtain ⟨ha, hs⟩ := small_cons.mp hr
    obtain ⟨t, ht, hb, hc, hm⟩ := ih hs fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rcases hl z List.mem_cons_self with e|e
    · refine ⟨(z.1, P)::t, by simp [ht], small_cons.mpr ⟨ha, hb⟩, ?_, ?_⟩
      · simpa using hc
      · rw [Many.mix, Many.mix, hm, e]
    · refine ⟨(-z.1, Q.sc (-1))::t, by simp [ht],
        small_cons.mpr ⟨by simpa using ha, hb⟩, ?_, ?_⟩
      · simpa using hc
      · rw [Many.mix, Many.mix, hm, e, sc_sc, neg_mul_neg, mul_one]

/-- Negation bijects the admissible couplings in both normalisations. -/
theorem D_difference (m : Bool) (P Q : Dist G) :
    D m P (Q.sc (-1)) =
      sSup {x : ℝ | ∃ W : Dist (G × G), Joins m P Q W ∧
        x = (W.map fun z => z.1 - z.2).H} - M P Q := by
  rw [D, cap, M, H_neg, M]
  congr 2
  ext x
  constructor
  · rintro ⟨W, hw, rfl⟩
    have h := hw.map id ((-1 : ℤ) • ·)
    rw [map_id, ← sc, sc_sc, neg_mul_neg, mul_one, sc_one] at h
    refine ⟨_, h, ?_⟩
    simp only [out, map_map, id_eq, neg_one_smul, sub_neg_eq_add]
  · rintro ⟨W, hw, rfl⟩
    have h := hw.map id ((-1 : ℤ) • ·)
    rw [map_id] at h
    refine ⟨_, h, ?_⟩
    simp only [out, map_map, id_eq, neg_one_smul, sub_eq_add_neg]

/-- The paper charges the entropy of X−Y, with arbitrary couplings for m = true
and independent inputs for m = false. The summands on the left are independent. -/
theorem mixed_bound (m : Bool) (P Q : Dist G) {l : Terms G} {r : ℕ}
    (hr : small r l) (hl : ∀ z ∈ l, z.2 = P ∨ z.2 = Q) :
    (Many.mix (point 0) l).H ≤ M P Q + (C m l.length r + 12*l.length) * D m P (Q.sc (-1)) := by
  obtain ⟨t, ht, hb, hc, hm⟩ := reflect_terms P Q hr hl
  have h := mixed_plus m P (Q.sc (-1)) hb hc
  rw [ht, hm, M, H_neg] at h
  exact h

end Projections.Dilate.Anchor
