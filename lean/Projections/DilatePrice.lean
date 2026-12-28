import Projections.DilateNoise

namespace Projections.Dilate

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

open Projections.Dilate.Dist

theorem H_left (P Q : Dist G) : P.H ≤ M P Q + d P Q := by
  unfold d
  linarith [H_cv_left P Q]

theorem H_left' (P Q : Dist G) : M P Q - d P Q ≤ P.H := by
  unfold d M
  linarith [H_cv_right P Q]

theorem H_right (P Q : Dist G) : Q.H ≤ M P Q + d P Q := by
  rw [d_comm,M_comm]
  exact H_left Q P

theorem H_right' (P Q : Dist G) : M P Q - d P Q ≤ Q.H := by
  rw [d_comm,M_comm]
  exact H_left' Q P

theorem self_le (P Q : Dist G) : self P ≤ 2*d P Q := by
  have h := relay (P.prod P) Q Prod.fst Prod.snd 1
  have e : (P.prod P).map (fun x => x.1 - (1:ℤ) • x.2) = P.cv (P.sc (-1)) := by
    ext t
    simp only [ev_map,ev_prod,ev_cv,ev_sc,one_smul,neg_one_smul,sub_eq_add_neg]
  rw [e,map_fst,map_snd,sc_one] at h
  unfold self d M
  linarith

theorem mixed_le (P Q : Dist G) : (P.cv (Q.sc (-1))).H ≤ M P Q + 2*d P Q := by
  have h := independent_difference_of_entropy (P.prod Q).raw Prod.fst Prod.snd
    (by rw [← H_map,← H_map,← H_map,map_fst,map_snd]
        change ((P.prod Q).map id).H = _
        rw [map_id,H_prod])
  have e : (P.prod Q).map (fun x => x.1 - x.2) = P.cv (Q.sc (-1)) := by
    ext t
    simp only [ev_map,ev_prod,ev_cv,ev_sc,neg_one_smul,sub_eq_add_neg]
  rw [← H_map,← H_map,← H_map,← H_map,e,map_fst,map_snd] at h
  change _ ≤ 2 * (P.cv Q).H - _ at h
  unfold d M
  linarith

theorem double_le (P Q : Dist G) : (P.cv P).H - P.H ≤ 3*d P Q := by
  have h := channel P Q P 1
  rw [sc_one,sc_one,cv_comm Q] at h
  have e := mixed_le P Q
  unfold d M at *
  linarith

theorem H_cv_split (P Q S : Dist G) :
    (P.cv (Q.cv S)).H - P.H ≤ ((P.cv Q).H - P.H) + ((P.cv S).H - P.H) := by
  rw [← cv_assoc]
  linarith [P.H_cv_mono Q S]

theorem base_noise (P Q : Dist G) : (P.cv (noise P Q)).H - P.H ≤ 10*d P Q := by
  rw [noise,sc_cv]
  apply le_trans (H_cv_split _ _ _)
  apply le_trans (add_le_add (H_cv_split _ _ _) (H_cv_split _ _ _))
  have hs := self_le P Q
  unfold self at hs
  have h := H_left' P Q
  have hh : (P.cv Q).H = M P Q + d P Q := by unfold d; ring
  linarith [double_le P Q,mixed_le P Q]


theorem init_noise (P Q : Dist G) (n : ℕ) :
    (Z P Q n).H - M P Q ≤ (1+10*n)*d P Q := by
  have h : (P.cv (Z P Q n)).H - P.H ≤ 10*n*d P Q := by
    induction n with
    | zero => simp [Z,rep_zero,cv_zero]
    | succ n ih =>
      rw [Nat.cast_succ]
      change (P.cv ((Z P Q n).cv (noise P Q))).H - _ ≤ _
      linarith [base_noise P Q,H_cv_split P (Z P Q n) (noise P Q)]
  linarith [H_left P Q,H_cv_right P (Z P Q n)]

theorem Z_bound (P Q : Dist G) (m : Bool) (n : ℕ) (hn : 0 < n) :
    (Z P Q n).H - M P Q ≤ 24 * n * D m P Q := by
  apply le_trans (init_noise _ _ _)
  apply mul_le_mul _ (d_le_D m P Q) (d_nonneg P Q) (by positivity)
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith

theorem target_swap (a b : ℤ) (P Q : Dist G) :
    ((P.sc a).cv (Q.sc b)).H ≤ M P Q + R a b P Q + 2*d P Q := by
  have h₁ := channel P Q (Q.sc b) a
  have h₂ := channel Q P (Q.sc a) b
  rw [cv_comm (Q.sc b)] at h₂
  have h₃ := mixed_le Q P
  rw [d_comm Q,M_comm Q] at h₃
  have h₄ := mixed_le P Q
  unfold R M at *
  linarith [d_nonneg P Q]

end
end Projections.Dilate

