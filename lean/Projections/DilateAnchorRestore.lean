import Projections.DilateAnchorPost

namespace Projections.Dilate.Anchor

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

open Projections.Dilate.Dist Projections.Dilate.Many

namespace Aux
variable {n : ℕ} (s : Copies G F n)


theorem restore {r : ℕ} (P Q : Dist G) (L T : Dist F) {l : Terms G} (hl : small r l)
    (A B : Dist F) (b : ℝ)
    (h : ∀ K : Terms F, K.length = l.length → small r K →
      (Many.mix A K).H + (Many.mix B K).H ≤ b +
      6*(fee (charge s P L) K + fee (charge s Q T) K)) :
    (Many.mix A (applyTo s.dup l)).H + (Many.mix B (applyTo s.dup l)).H ≤
      b + (fee (bill s P L) l + fee (bill s Q T) l) := by
  induction l generalizing A B b with
  | nil =>
    simpa only [applyTo,List.map_nil,fee,mul_zero,zero_add] using h [] rfl (by simp [small])
  | cons z l ih =>
    obtain ⟨ha,ht⟩ := small_cons.mp hl
    have hy (u : G) := ih ht (((s.post z.2 u).sc z.1).cv A) (((s.post z.2 u).sc z.1).cv B)
      (b+6*(charge s P L (s.post z.2 u)+charge s Q T (s.post z.2 u))) (by
        intro K hk hr
        have he := h ((z.1,s.post z.2 u)::K)
          (by simp only [List.length_cons,hk]) (small_cons.mpr ⟨ha,hr⟩)
        rw [mix_left,mix_left]
        rw [Many.mix,Many.mix,fee,fee] at he
        linarith only [he])
    have hh := (s.probe z.2).ev_mono fun u _ => hy u
    simp only [mix_left,ev,FinProb.avg_add,FinProb.avg_const,FinProb.avg_mul] at hh
    change (((s.dup z.2).sc z.1).cv (Many.mix A (applyTo s.dup l))).H +
      (((s.dup z.2).sc z.1).cv (Many.mix B (applyTo s.dup l))).H ≤
      b + (bill s P L z.2 + fee (bill s P L) l + (bill s Q T z.2 + fee (bill s Q T) l))
    rw [bill,bill]
    linarith only [hh,s.mix_cond z.2 (Many.mix A (applyTo s.dup l)) z.1,
      s.mix_cond z.2 (Many.mix B (applyTo s.dup l)) z.1]

variable {m : Bool} {P Q : Dist G} {L T : Dist F} {W : Dist (G × G)}

theorem average {r : ℕ} (hW : Joins m (coarse s P L) (coarse s Q T) W)
    {K : Terms F} (hk : small r K) :
    gain L K + gain T K ≤
    2*C m K.length r * W.ev (fun z => D m (law s P L z.1) (law s Q T z.2)) +
      6 * (fee (charge s P L) K + fee (charge s Q T) K) := by
  have he := W.ev_mono fun z _ => C_spec m (law s P L z.1) (law s Q T z.2) rfl hk
  have h₁ := law_mix s P L K
  have h₂ := law_mix s Q T K
  have h₃ := law_fee s P L K
  have h₄ := law_fee s Q T K
  rw [← hW.left,ev_map] at h₁ h₃
  rw [← hW.right,ev_map] at h₂ h₄
  simp only [value,price,div_eq_inv_mul,ev,FinProb.avg_sub,
    FinProb.avg_add,FinProb.avg_mul] at he
  linarith only [he,h₁,h₂,h₃,h₄]

theorem split {k r : ℕ} (hc : 0 ≤ C m k r)
    (hW : Joins m (coarse s P L) (coarse s Q T) W)
    {l : Terms G} (hl : small r l) (hk : l.length = k) :
    C m k r * (W.out.H - M (coarse s P L) (coarse s Q T)) +
      value L T (applyTo s.dup l) ≤ C m k r * (D m P Q + D m L T) +
      8*price P Q l + k * (M (coarse s P L) (coarse s Q T)-M P Q) := by
  have hd := Split.project (f:=s.f) hW
  have hu := mul_le_mul_of_nonneg_left hd hc
  let b := L.H+T.H+2*C m k r * W.ev (fun z => D m (law s P L z.1) (law s Q T z.2))
  have hh := restore s P Q L T hl L T b (by
    intro K he hK
    have ha := average s hW hK
    rw [he,hk,gain,gain] at ha
    unfold b
    linarith only [ha])
  have hl₁ := bill_fee s P L l
  have hl₂ := bill_fee s Q T l
  rw [hk] at hl₁ hl₂
  unfold b at hh
  unfold value gain price M
  unfold M at hu
  unfold law at hh
  unfold coarse at hl₁ hl₂ ⊢
  linarith only [hu,hh,hl₁,hl₂]

end Aux

end
end Projections.Dilate.Anchor

