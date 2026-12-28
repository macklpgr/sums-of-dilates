import Projections.ExactShinQ7A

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


/-! # Conditional product over a measure-preserving involution -/

noncomputable section
open Real Finset
open scoped Classical
namespace Projections.ExactShin

universe u
variable {Ω α β γ : Type u} (P : FinProb Ω) (z : Ω → γ) (rev : γ → γ)

structure Twin (Q : FinProb (Ω × Ω)) : Prop where
  mem : ∀ p ∈ Q.supp, p.1 ∈ P.supp ∧ p.2 ∈ P.supp ∧ z p.2 = rev (z p.1)
  swap_closed : ∀ p ∈ Q.supp, Prod.swap p ∈ Q.supp
  left : SameLaw Q Prod.fst P id
  swap : SameLaw Q Prod.swap Q id
  joint : ∀ {α β : Type u} (f : Ω → α) (g : Ω → β), Factors P z f → Factors P z g →
    ∀ x ∈ P.supp, ∀ y ∈ P.supp, z y = rev (z x) →
    Q.push (fun p => (f p.1, g p.2)) (f x, g y) =
      P.push f (f x) * P.push g (g y) / P.push z (z x)

private lemma flip_mass (hs : Function.Involutive rev) (h : SameLaw P (fun i => rev (z i)) P z)
    (x : γ) : P.push z (rev x) = P.push z x := by
  rw [FinProb.push_indicator,FinProb.push_indicator,← h (fun a => if a = rev x then 1 else 0)]
  simp only [hs.injective.eq_iff]

private def mass (p : Ω × Ω) :=
  if z p.2 = rev (z p.1) then P.w p.1 * P.w p.2 / P.push z (z p.1) else 0

private lemma mass_sum (hs : Function.Involutive rev) (h : SameLaw P (fun i => rev (z i)) P z) (x : Ω) (hx : x ∈ P.supp) : ∑ y ∈ P.supp, mass P z rev (x,y) = P.w x := by
  simp only [mass, ← sum_filter, div_eq_mul_inv, ← sum_mul, ← mul_sum]
  rw [← div_eq_mul_inv]
  change P.w x * P.push z (rev (z x)) / _ = _
  rw [flip_mass P z rev hs h]
  rcases (P.nonneg x).eq_or_lt with e | e
  · rw [← e, zero_mul, zero_div]
  exact mul_div_cancel_right₀ _ (P.push_pos z x hx e).ne'

private def cp (hs : Function.Involutive rev) (h : SameLaw P (fun i => rev (z i)) P z) : FinProb (Ω × Ω) where
  supp := (P.supp ×ˢ P.supp).filter fun p => z p.2 = rev (z p.1)
  w := mass P z rev
  nonneg := by
    intro p
    unfold mass
    split
    · exact div_nonneg (mul_nonneg (P.nonneg _) (P.nonneg _)) (P.push_nonneg _ _)
    exact le_rfl
  total := by
    rw [sum_filter]
    have hh (p : Ω × Ω) : (if z p.2 = rev (z p.1) then mass P z rev p else 0) = mass P z rev p := by
      unfold mass; split <;> rfl
    simp only [hh]
    change ∑ p ∈ P.supp ×ˢ P.supp, mass P z rev p = _
    rw [sum_product, ← P.total]
    exact sum_congr rfl (mass_sum P z rev hs h)
  outside := by
    intro p hp
    unfold mass
    split
    next h =>
      by_cases a : p.1 ∈ P.supp
      · have b : p.2 ∉ P.supp := fun b => hp (mem_filter.mpr ⟨mem_product.mpr ⟨a,b⟩,h⟩)
        simp [P.outside _ b]
      simp [P.outside _ a]
    rfl

variable (hs : Function.Involutive rev) (h : SameLaw P (fun i => rev (z i)) P z)

private lemma cp_avg (t : Ω × Ω → ℝ) : (cp P z rev hs h).avg t =
    ∑ x ∈ P.supp, ∑ y ∈ P.supp, mass P z rev (x,y) * t (x,y) := by
  simp only [cp, FinProb.avg, sum_filter, sum_product]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
  unfold mass; split <;> simp


include hs h in
private lemma mass_swap (x y : Ω) : mass P z rev (x,y) = mass P z rev (y,x) := by
  have he (x y : Ω) : z x = rev (z y) ↔ z y = rev (z x) :=
    ⟨fun e => by rw [e,hs],fun e => by rw [e,hs]⟩
  by_cases hh : z y = rev (z x)
  · simp only [mass,if_pos hh,if_pos ((he x y).mpr hh)]
    rw [hh,flip_mass P z rev hs h,mul_comm]
  simp only [mass,if_neg hh,if_neg (mt (he x y).mp hh)]

include hs h in
theorem exists_twin : ∃ R, Twin P z rev R := by
  refine ⟨cp P z rev hs h,?_⟩
  constructor
  · simp [cp,and_assoc]
  · intro p hp
    simp only [cp, mem_filter, mem_product] at hp ⊢
    exact ⟨⟨hp.1.2,hp.1.1⟩,by simp [hp.2,hs _]⟩
  · intro t
    rw [cp_avg]
    apply sum_congr rfl
    intro x hx
    simp only [← sum_mul, mass_sum P z rev hs h x hx, id_eq]
  · intro t
    rw [cp_avg,cp_avg,sum_comm]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro x _
    rw [mass_swap P z rev hs h]
    rfl
  · intro α β f g hf hg x hx y hy hz
    rw [FinProb.push_indicator, cp_avg]
    rw [FinProb.push, FinProb.push, sum_filter, sum_filter, sum_mul]
    simp only [mul_sum, div_eq_mul_inv, sum_mul]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    by_cases a : f i = f x
    · by_cases b : g j = g y
      · simp [mass, a, b, hf i hi x hx a, hg j hj y hy b, hz, div_eq_mul_inv]
      simp [b]
    simp [a]


variable {P z rev} {R : FinProb (Ω × Ω)} {f : Ω → α} {g : Ω → β}

lemma Twin.right (h : Twin P z rev R) : SameLaw R Prod.snd P id := by
  intro t
  exact (h.swap (fun p => t p.1)).trans (h.left t)

lemma Twin.ci (h : Twin P z rev R) (hf : Factors P z f) (hg : Factors P z g) :
    ent P f + ent P g - ent P z - ent R (fun p => (f p.1,g p.2)) = 0 := by
  rw [ent_avg, ent_avg, ent_avg, ent_avg]
  have hl (t : Ω → ℝ) : P.avg t = R.avg (fun p => t p.1) := (h.left t).symm
  have hr (t : Ω → ℝ) : P.avg t = R.avg (fun p => t p.2) := (h.right t).symm
  rw [hl (fun x => -log (P.push f (f x))), hr (fun x => -log (P.push g (g x))),
    hl (fun x => -log (P.push z (z x))), ← R.avg_add, ← R.avg_sub, sub_eq_zero]
  apply le_antisymm <;> apply R.avg_mono <;> intro p hp hq
  all_goals
    obtain ⟨a,b,c⟩ := h.mem p hp
    have he := h.joint f g hf hg _ a _ b c
    have ht := R.push_pos (fun p => (f p.1, g p.2)) p hp hq
    rw [he] at ht
    have ha : P.push f (f p.1) ≠ 0 := by intro e; simp [e] at ht
    have hb : P.push g (g p.2) ≠ 0 := by intro e; simp [e] at ht
    have hc : P.push z (z p.1) ≠ 0 := by intro e; simp [e] at ht
    simp only [he, log_div (mul_ne_zero ha hb) hc, log_mul ha hb]
    linarith


end Projections.ExactShin
