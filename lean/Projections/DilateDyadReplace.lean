import Projections.DilateDyadMix

/-! # The price of coupling the conditioning labels

For an independent copy of the second label the channel bound costs a
conditional difference entropy. Coarsening the two labels to their difference
eliminates the dependence of this estimate on the size of the observation.
-/
noncomputable section
namespace Projections.Dilate.Dyad
open ExactShin Real Projections.Dilate.Dist Projections.Dilate.Split
open scoped Classical
variable {G : Type} [AddCommGroup G]

theorem replace_right (a b : ℤ) (P : Dist (G × G)) {W : Dist (G × G)}
    (hW : Joins true (P.map Prod.fst) (P.map Prod.fst) W) :
    (labels P).ev (fun z => (fibres a b P z).H) ≤
      W.ev (fun z => (fibres a b P z).H) + self P := by
  let U := P.map Prod.fst
  have he (z : G × G) :
      U.ev (fun w => (fibres a b P (z.1,w)).H) ≤ (fibres a b P z).H +
        U.ev (fun w => (fibres 1 (-1) P (w,z.2)).H) - (P.given z.2).H := by
    have hh (w : G) : (fibres a b P (z.1,w)).H ≤ (fibres a b P z).H +
        (fibres 1 (-1) P (w,z.2)).H - (P.given z.2).H := by
      rw [fibre_diff]
      unfold fibres pair
      rw [cv_comm,cv_comm ((P.given z.1).sc a)]
      exact channel _ _ _ _
    have hh' := U.ev_mono (fun w _ => hh w)
    unfold ev at *
    rwa [U.raw.avg_sub,U.raw.avg_add,U.raw.avg_const,U.raw.avg_const] at hh'
  have hx (f : G → ℝ) : W.ev (fun z => f z.1) = U.ev f := by
    rw [← ev_map,hW.left]
  have hy (f : G → ℝ) : W.ev (fun z => f z.2) = U.ev f := by
    rw [← ev_map,hW.right]
  have hh := W.ev_mono (fun z _ => he z)
  simp only [ev, FinProb.avg_sub, FinProb.avg_add] at hh
  have herv (X : Dist (G × G)) (r : G × G → ℝ) : X.raw.avg r = X.ev r := rfl
  have heru (r : G → ℝ) : U.raw.avg r = U.ev r := rfl
  simp only [herv,heru] at hh
  rw [hx (fun v => U.ev (fun w => (fibres a b P (v,w)).H)),
    hy (fun v => U.ev (fun w => (fibres 1 (-1) P (w,v)).H)),
    hy (fun v => (P.given v).H)] at hh
  rw [ev_swap U U (fun v w => (fibres 1 (-1) P (w,v)).H)] at hh
  have hd := difference P
  rw [labels,ev_prod] at hd ⊢
  rw [self]
  unfold U at hh
  rw [H_given] at hh
  linarith only [hh,hd]

theorem replace_R (a b : ℤ) (P : Dist (G × G)) {W : Dist (G × G)}
    (hW : Joins true (P.map Prod.fst) (P.map Prod.fst) W) :
    (labels P).ev (fun z => R a b (P.given z.1) (P.given z.2)) ≤
      W.ev (fun z => R a b (P.given z.1) (P.given z.2)) + self P := by
  have hl : Joins true (P.map Prod.fst) (P.map Prod.fst) (labels P) := Joins.prod _ _ _
  have h₁ := ev_M (P:=P) (Q:=P) hW
  have h₂ := ev_M (P:=P) (Q:=P) hl
  have h₃ := replace_right a b P hW
  have h₄ := replace_right b a P hW
  simp only [R,fibres,pair,ev,div_eq_inv_mul,FinProb.avg_mul,FinProb.avg_add,
    FinProb.avg_sub] at h₁ h₂ h₃ h₄ ⊢
  linarith only [h₁,h₂,h₃,h₄]

end Projections.Dilate.Dyad
