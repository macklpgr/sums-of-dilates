import Projections.DilatePivot

/-! # Conditioning two independent copies on their separate labels -/
noncomputable section
namespace Projections.Dilate.Dyad
open ExactShin Real Projections.Dilate.Dist Projections.Dilate.Split
open scoped Classical
variable {G : Type} [AddCommGroup G]

def pair (a b : ℤ) (X Y : Dist G) := (X.sc a).cv (Y.sc b)
def labels (P : Dist (G × G)) := (P.map Prod.fst).prod (P.map Prod.fst)
def fibres (a b : ℤ) (P : Dist (G × G)) (z : G × G) :=
  pair a b (P.given z.1) (P.given z.2)

lemma mixture (a b : ℤ) (P : Dist (G × G)) :
    (labels P).joint (fibres a b P) =
      (P.prod P).map (fun z => ((z.1.1,z.2.1),a • z.1.2 + b • z.2.2)) := by
  ext t
  rw [ev_joint,ev_map,ev_prod]
  unfold labels
  rw [ev_prod]
  simp only [fibres,pair,ev_cv,ev_sc]
  calc
    _ = (P.map Prod.fst).ev (fun u => (P.given u).ev (fun x =>
        (P.map Prod.fst).ev (fun v => (P.given v).ev (fun y =>
        t ((u,v),a • x + b • y))))) := by
      apply ev_congr
      intro u _
      exact ev_swap _ _ _
    _ = _ := by
      have hx (u x : G) := P.ev_given (fun z => t ((u,z.1),a • x + b • z.2))
      dsimp only at hx
      simp only [hx]
      exact P.ev_given (fun z => P.ev (fun w => t ((z.1,w.1),a • z.2 + b • w.2)))

lemma pair_sub (P Q : Dist G) :
    (P.prod Q).map (fun z => z.1-z.2) = P.cv (Q.sc (-1)) := by
  ext t
  simp only [ev_map,ev_prod,ev_cv,ev_sc,neg_one_smul,sub_eq_add_neg]

lemma fibre_diff (P : Dist (G × G)) (z : G × G) :
    fibres 1 (-1) P z = (P.given z.1).cv ((P.given z.2).sc (-1)) := by
  rw [fibres,pair,sc_one]

theorem difference (P : Dist (G × G)) :
    (P.map Prod.fst).H + (labels P).ev (fun z => (fibres 1 (-1) P z).H) ≤
      (P.cv (P.sc (-1))).H := by
  have hc := H_coarse (labels P) (fibres 1 (-1) P) (fun z => z.1-z.2)
  rw [mixture,map_map,labels,pair_sub] at hc
  have ht : (P.prod P).map
      (fun z => (z.1.1 - z.2.1, (1:ℤ) • z.1.2 + (-1:ℤ) • z.2.2)) =
        P.cv (P.sc (-1)) := by
    rw [← pair_sub]
    simp only [one_smul,neg_one_smul,← sub_eq_add_neg]
    rfl
  rw [ht] at hc
  exact le_trans (add_le_add_left (H_cv_left _ _) _) hc

end Projections.Dilate.Dyad
