import Projections.DilateAnchorProduct

namespace Projections.Dilate.Anchor

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

open Projections.Dilate.Dist Projections.Dilate.Many


open Rows

theorem pair (m : Bool) (P Q : Dist G) (l : Terms G) (a : ℤ) :
    Nonempty (Rows m P Q l 2 ((P.cv Q).sc a) ((P.cv Q).sc a)) := by
  let b := single m P Q l a
  have h : Nonempty (Rows m P Q l 2 ((P.sc a).cv (Q.sc a)) ((Q.sc a).cv (P.sc a))) :=
    ⟨b.join b.swap⟩
  rw [cv_comm (Q.sc a)] at h
  rwa [sc_cv]

theorem chunk (m : Bool) (P Q : Dist G) (l : Terms G) :
    Nonempty (Rows m P Q l 4 (noise P Q) (noise P Q)) := by
  obtain ⟨a⟩ := pair m P Q l 1
  obtain ⟨b⟩ := pair m P Q l (-1)
  have h := a.join b
  rw [sc_one] at h
  exact ⟨h⟩

theorem seed (m : Bool) (P Q : Dist G) (l : Terms G) (b : ℕ) (hb : 0 < b) :
    ∃ (n : ℕ) (U V : Dist G) (_ : Rows m P Q l n U V),
      n+1 = 4*b ∧ P.cv U = Z P Q b ∧ Q.cv V = Z P Q b := by
  induction b,hb using Nat.le_induction with
  | base =>
    obtain ⟨a⟩ := pair m P Q l (-1)
    have h := (single m P Q l 1).swap.join a
    rw [sc_one,sc_one] at h
    refine ⟨3,_,_,h,rfl,?_,?_⟩
    · rw [← cv_assoc,Z,rep_one,noise]
    · rw [← cv_assoc,cv_comm Q P,Z,rep_one,noise]
  | succ b _ ih =>
    obtain ⟨n,U,V,w,hn,hu,hv⟩ := ih
    obtain ⟨a⟩ := chunk m P Q l
    refine ⟨n+4,_,_,w.join a,by omega,?_,?_⟩
    · rw [← cv_assoc,hu]; rfl
    · rw [← cv_assoc,hv]; rfl

variable {m : Bool} {k r : ℕ} {ε : ℝ} {P Q : Dist G} {l : Terms G}

theorem Strong.bound (h : Strong m k r ε P Q l) (hk : 0 < k) (he : 0 < ε)
    (hc : 0 < C m k r) {b : ℕ} (hb : 0 < b) (ht : 4*b*ε ≤ 1) :
    C m k r * D m (Z P Q b) (Z P Q b) ≤
      (C m k r+36*k)*D m P Q + k*((Z P Q b).H-M P Q) := by
  obtain ⟨n,U,V,t,hn,hu,hv⟩ := seed m P Q l b hb
  have ha : Aux.coarse t.s P t.L = Z P Q b := by rw [Aux.coarse,t.fst,hu]
  have hz : Aux.coarse t.s Q t.T = Z P Q b := by rw [Aux.coarse,t.snd,hv]
  have h₁ : (n:ℝ)+1 = 4*b := by exact_mod_cast hn
  have h₂ : (n:ℝ)*ε+ε ≤ 1 := by linarith only [ht,congrArg (· * ε) h₁]
  have h₃ : ε ≤ 1 := by nlinarith
  rw [← le_div_iff₀' hc]
  apply D_le
  intro W hW
  have hw : Joins m (Aux.coarse t.s P t.L) (Aux.coarse t.s Q t.T) W := by rwa [ha,hz]
  have hi := Aux.split t.s hc.le hw h.size h.len
  rw [ha,hz,t.num] at hi
  rw [le_div_iff₀' hc]
  have hd := mul_le_mul_of_nonneg_left t.den hc.le
  have hg := mul_le_mul_of_nonneg_left h.good.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hs := mul_le_mul_of_nonneg_right (show (n:ℝ)*ε ≤ k by linarith) h.pos.le
  have hc₁ := mul_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k) h.pos.le
  rw [show M (Z P Q b) (Z P Q b) = (Z P Q b).H by unfold M; ring] at hi ⊢
  linarith only [hi,hd,hg,hs,hc₁,h.price_le h₃ hk]

end
end Projections.Dilate.Anchor

