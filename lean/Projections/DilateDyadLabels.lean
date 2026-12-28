import Projections.DilateDyadRecovery

/-! # The conditional target retains the product of the two coefficients -/
noncomputable section
namespace Projections.Dilate.Dyad
open ExactShin Real Projections.Dilate.Dist Projections.Dilate.Split
open scoped Classical
variable {G : Type} [AddCommGroup G]

theorem regroup (W : Dist G) (a b : ℤ) :
    (labels (diag W a)).joint (fibres 1 (-b) (diag W a)) =
      ((W.prod W).prod (W.prod W)).map (recode a b) := by
  rw [mixture]
  ext t
  have hnm (x : G) : negMul a x = (-a) • x := rfl
  simp only [diag,observe,ev_map,ev_prod,recode,hnm,one_smul]
  apply ev_congr
  intro x _
  simpa only [ev_prod] using
    (ev_swap (W.prod W) W (fun p y => t ((x+(-a) • p.1,p.2+(-a) • y),p.1+(-b) • y)))

lemma symmetric (a b : ℤ) (P : Dist (G × G)) :
    (labels P).ev (fun z => R a b (P.given z.1) (P.given z.2)) =
     (labels P).ev (fun z => (fibres a b P z).H) + (P.map Prod.fst).H - P.H := by
  have he : (labels P).ev (fun z => (fibres b a P z).H) =
      (labels P).ev (fun z => (fibres a b P z).H) := by
    rw [labels,ev_prod,ev_prod,ev_swap _ _ (fun x y => (fibres b a P (x,y)).H)]
    simp only [fibres,pair,cv_comm _ ((P.given _).sc a)]
  have hm := ev_M (P:=P) (Q:=P)
    (show Joins true (P.map Prod.fst) (P.map Prod.fst) (labels P) from Joins.prod _ _ _)
  rw [M_self,M_self] at hm
  simp only [R,fibres,pair,ev,div_eq_inv_mul,FinProb.avg_mul,FinProb.avg_add,
    FinProb.avg_sub] at he hm ⊢
  linarith only [he,hm]

theorem lift_ind (W : Dist G) (a b : ℤ) :
    (bg W (a*b)).H - (bg W a).H ≤ (labels (diag W a)).ev
      (fun z => R 1 (-b) ((diag W a).given z.1) ((diag W a).given z.2)) := by
  have hs := entropy_recover W a b
  rw [← regroup,H_joint] at hs
  rw [symmetric,diag_fst,diag_H]
  have he : (labels (diag W a)).H = (bg W a).H+(bg W a).H := by
    rw [labels,H_prod,diag_fst]
  linarith only [hs,he]

theorem lift (W : Dist G) (a b : ℤ) {J : Dist (G × G)}
    (hJ : Joins true (bg W a) (bg W a) J) :
    (bg W (a*b)).H - (bg W a).H ≤ J.ev
      (fun z => R 1 (-b) ((diag W a).given z.1) ((diag W a).given z.2)) +
       4 * D true W W := by
  rw [← diag_fst] at hJ
  exact (lift_ind W a b).trans ((replace_R 1 (-b) _ hJ).trans
    (add_le_add_right (diag_self W a) _))

end Projections.Dilate.Dyad
