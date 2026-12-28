import Projections.DilateMany

namespace Projections.Dilate.Many

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

open Projections.Dilate.Dist


def ratios (k r : ℕ) : Set ℝ :=
  {x | x = 0 ∨ ∃ (G : Type) (_ : AddCommGroup G) (Q : Dist G) (l : Terms G),
    l.length = k ∧ small r l ∧ 0 < cost Q l ∧ x = gain Q l / cost Q l}

def opt (k r : ℕ) := sSup (ratios k r)

theorem bdd (k r : ℕ) : BddAbove (ratios k r) := by
  refine ⟨14+12*r,?_⟩
  rintro x (rfl|⟨G,i,Q,l,_,hl,h,rfl⟩)
  · positivity
  · exact (div_le_iff₀ h).mpr (crude_gain Q hl)

theorem opt_spec {k r : ℕ} (Q : Dist G) {l : Terms G} (hk : l.length = k) (hr : small r l) :
    gain Q l ≤ opt k r * cost Q l := by
  rcases (cost_nn Q l).eq_or_lt with h|h
  · have ht := crude_gain Q hr
    rwa [← h,mul_zero] at ht ⊢
  exact (div_le_iff₀ h).mp (le_csSup (bdd k r)
    (Or.inr ⟨G,inferInstance,Q,l,hk,hr,h,rfl⟩))

structure Near (k r : ℕ) (ε : ℝ) (Q : Dist G) (l : Terms G) : Prop where
  len : l.length = k
  size : small r l
  pos : 0 < cost Q l
  good : (opt k r - ε) * cost Q l < gain Q l

theorem find {k r : ℕ} {ε : ℝ} (he : 0 < ε) (h : ε ≤ opt k r) :
    ∃ (F : Type) (_ : AddCommGroup F) (Q : Dist F) (l : Terms F), Near k r ε Q l := by
  obtain ⟨x,hx,hx'⟩ := exists_lt_of_lt_csSup
    (show (ratios k r).Nonempty from ⟨0,Or.inl rfl⟩)
    (show opt k r - ε < sSup (ratios k r) from sub_lt_self _ he)
  rcases hx with rfl|⟨F,i,Q,l,hk,hr,hp,rfl⟩
  · linarith only [hx',h]
  · exact ⟨F,i,Q,l,hk,hr,hp,(lt_div_iff₀ hp).mp hx'⟩

/-- A memoryless copy channel followed by one homomorphism. -/
structure Copies (G F : Type) [AddCommGroup G] [AddCommGroup F] (n : ℕ) where
  dup : Dist G → Dist F
  entropy : ∀ P, (dup P).H = n*P.H
  linear : ∀ P Q, (dup P).cv (dup Q) = dup (P.cv Q)
  scalar : ∀ P a, (dup P).sc a = dup (P.sc a)
  f : F →+ G

namespace Copies
variable {n : ℕ} (s : Copies G F n)

def probe (P : Dist G) := P.cv ((s.dup P).map s.f)
def post (P : Dist G) := (Split.observe P (s.dup P) s.f).given

theorem post_H (P : Dist G) :
    (s.probe P).ev (fun u => (s.post P u).H) = P.H + (s.dup P).H - (s.probe P).H := by
  simp only [probe,post,← Split.observe_fst,Dist.H_given,Split.observe_H]

theorem post_bind (P : Dist G) :
    (s.probe P).bind (s.post P) = s.dup P := by
  rw [probe,post,← Split.observe_fst,Dist.bind_given,Split.observe_snd]

theorem dup_d (P Q : Dist G) : d (s.dup P) (s.dup Q) = n*d P Q := by
  simp only [d,M,s.linear,s.entropy]
  ring

theorem dup_mix (B : Dist G) (l : Terms G) :
    mix (s.dup B) (applyTo s.dup l) = s.dup (mix B l) := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    change ((s.dup z.2).sc z.1).cv (mix (s.dup B) (applyTo s.dup l)) = _
    rw [ih,s.scalar,s.linear,mix]

end Copies

end
end Projections.Dilate.Many

