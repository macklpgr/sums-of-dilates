import Projections.DilateManyPost

namespace Projections.Dilate.Many

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

open Projections.Dilate.Dist

namespace Copies
variable {n : ℕ} (s : Copies G F n)


def slope (Q : Dist G) (C : ℝ) (P : Dist G) :=
  C * (s.probe P).ev (fun v => s.charge Q (s.post P v)) + ((s.probe P).H - P.H)

/-- Conditioning successively, with the previously restored independent
inputs included in the background B. -/
theorem restore {r : ℕ} {C : ℝ} (Q : Dist G) {l : Terms G} (hl : small r l)
    (B : Dist F) (b : ℝ)
    (h : ∀ K : Terms F, K.length = l.length → small r K →
      (mix B K).H ≤ b + C * fee (s.charge Q) K) :
    (mix B (applyTo s.dup l)).H ≤ b + fee (s.slope Q C) l := by
  induction l generalizing B b with
  | nil =>
    simpa only [applyTo,List.map_nil,fee,mul_zero] using h [] rfl (by simp [small])
  | cons z l ih =>
    obtain ⟨ha,ht⟩ := small_cons.mp hl
    have hy (u : G) := ih ht (((s.post z.2 u).sc z.1).cv B)
      (b+C*s.charge Q (s.post z.2 u)) (by
        intro K hk hr
        have he := h ((z.1,s.post z.2 u)::K)
          (by simp only [List.length_cons,hk]) (small_cons.mpr ⟨ha,hr⟩)
        rw [mix_left]
        rw [mix,fee] at he
        linarith only [he])
    have hh := (s.probe z.2).ev_mono fun u _ => hy u
    simp only [mix_left,ev,FinProb.avg_add,FinProb.avg_const,FinProb.avg_mul] at hh
    change (((s.dup z.2).sc z.1).cv (mix B (applyTo s.dup l))).H ≤
      b + (s.slope Q C z.2 + fee (s.slope Q C) l)
    rw [slope]
    linarith only [hh,s.mix_cond z.2 (mix B (applyTo s.dup l)) z.1]

theorem slope_bound (Q : Dist G) {C : ℝ} (hc : 2 ≤ C) (P : Dist G) :
    s.slope Q C P + (C-2)/3*d (s.probe Q) (s.probe Q) ≤
      (C*(n+1)+2)*d Q P + ((s.probe Q).H - Q.H) := by
  have hd := double_le (s.probe Q) (s.probe P)
  have e : d (s.probe Q) (s.probe Q) ≤ 3*d (s.probe Q) (s.probe P) := by
    rw [d,M]
    linarith
  have ht := mul_le_mul_of_nonneg_left e (show 0 ≤ C-2 by linarith)
  have hs := mul_le_mul_of_nonneg_left (s.charge_bound Q P) (show 0 ≤ C by linarith)
  unfold slope
  linarith only [ht,hs,H_left Q P,H_right' Q P,H_left' (s.probe Q) (s.probe P),
    H_right (s.probe Q) (s.probe P)]

theorem many_bound (Q : Dist G) {C : ℝ} (hc : 2 ≤ C) (l : Terms G) :
    fee (s.slope Q C) l + l.length * ((C-2)/3*d (s.probe Q) (s.probe Q)) ≤
      (C*(n+1)+2)*cost Q l + l.length*((s.probe Q).H-Q.H) := by
  induction l with
  | nil => simp [cost,fee]
  | cons z l ih =>
    rw [List.length_cons,Nat.cast_succ,fee]
    change _ ≤ _ * (d Q z.2 + cost Q l) + _
    linarith only [ih,s.slope_bound Q hc z.2]

theorem split {k r : ℕ} {Q : Dist G} {l : Terms G} {ε : ℝ}
    (h : Near k r ε Q l) (hc : 2 ≤ opt k r) :
    k*((opt k r-2)/3*d (s.probe Q) (s.probe Q)) ≤
      (opt k r+2+n*ε)*cost Q l + k*((s.probe Q).H-Q.H) := by
  have he := s.restore (C:=opt k r) Q h.size (s.dup Q) (s.dup Q).H (by
    intro K hk hr
    have e := s.root Q hr
    rw [hk,h.len,gain] at e
    linarith only [e])
  rw [s.dup_mix,s.entropy,s.entropy] at he
  have hm := s.many_bound Q hc l
  rw [h.len] at hm
  have hg := mul_le_mul_of_nonneg_left h.good.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  unfold gain at hg
  linarith only [he,hm,hg]

end Copies

end
end Projections.Dilate.Many

