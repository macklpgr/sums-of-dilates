import Projections.DilateDyadReplace

/-! # Exact product of coefficients from two conditional samples -/
noncomputable section
namespace Projections.Dilate.Dyad
open ExactShin Real Projections.Dilate.Dist Projections.Dilate.Split
open scoped Classical
variable {G : Type} [AddCommGroup G]

def negMul (a : ℤ) : G →+ G where
  toFun x := (-a) • x
  map_zero' := smul_zero _
  map_add' _ _ := smul_add _ _ _

def bg (W : Dist G) (a : ℤ) := W.cv (W.sc (-a))
def diag (W : Dist G) (a : ℤ) := observe W W (negMul a)

lemma diag_fst (W : Dist G) (a : ℤ) :
    (diag W a).map Prod.fst = bg W a := observe_fst _ _ _

lemma diag_H (W : Dist G) (a : ℤ) : (diag W a).H = W.H + W.H :=
  observe_H W W _

lemma diag_self (W : Dist G) (a : ℤ) : self (diag W a) ≤ 4 * D true W W := by
  have he : (diag W a).cv ((diag W a).sc (-1)) =
      diag (W.cv (W.sc (-1))) a := by
    unfold diag observe
    rw [← cv_prod,← sc_prod]
    let f : G × G →+ G × G :=
      { toFun := fun z => (z.1 + negMul a z.2,z.2)
        map_zero' := by simp
        map_add' := by
          intro x y
          simp only [Prod.fst_add,Prod.snd_add,map_add,Prod.mk_add_mk]
          congr 1
          abel }
    change _ = ((W.prod W).cv ((W.prod W).sc (-1))).map f
    rw [map_cv _ _ f]
    have ht : ((W.prod W).sc (-1)).map f = ((W.prod W).map f).sc (-1) := by
      ext r
      simp only [ev_map,ev_sc,neg_one_smul,map_neg]
    rw [ht]
    rfl
  have hs := self_le W W
  unfold self at *
  rw [he,diag_H,diag_H]
  linarith only [hs,d_le_D true W W]

def recode (a b : ℤ) (z : (G × G) × G × G) :=
  ((z.1.1 + (-a) • z.2.1,z.2.2 + (-a) • z.1.2),z.2.1 + (-b) • z.1.2)

lemma recover (a b : ℤ) (z : (G × G) × G × G) :
    (recode a b z).1.1 + a • (recode a b z).2 = z.1.1+(-(a*b)) • z.1.2 := by
  simp only [recode,neg_smul,smul_add,smul_neg,mul_smul]
  abel

theorem entropy_recover (W : Dist G) (a b : ℤ) :
    (bg W (a*b)).H + (W.H+W.H) ≤
      (((W.prod W).prod (W.prod W)).map (recode a b)).H := by
  have h₁ (x y : (G × G) × G × G) (he : recode a b x = recode a b y) :
      x.1.1+(-(a*b)) • x.1.2 = y.1.1+(-(a*b)) • y.1.2 := by rw [← recover,he,recover]
  have h₂ (x i j : G × G) (he : recode a b (x,i) = recode a b (x,j)) : i = j := by
    have hi := Prod.mk.inj he
    exact Prod.ext (add_right_cancel hi.2) (add_right_cancel (Prod.mk.inj hi.1).2)
  have ht := H_link (W.prod W) (W.prod W) (recode a b)
    (fun x => x.1+(-(a*b)) • x.2) h₁ h₂
  have he : (W.prod W).map (fun x => x.1+(-(a*b)) • x.2) = bg W (a*b) := by
    ext t
    simp only [ev_map,ev_prod,bg,ev_cv,ev_sc]
  rwa [he,H_prod] at ht

end Projections.Dilate.Dyad
