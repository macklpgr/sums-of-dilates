import Projections.DilateHadEntropy

/-! # An inductive Hadamard transform on a pair of copies -/
noncomputable section
namespace Projections.Dilate.Had
open Projections.Dilate.Dist ExactShin
open scoped Classical
variable {G : Type} [AddCommGroup G]

def step (J : G →+ G) : G × G →+ G × G where
  toFun x := (J (x.1 + x.2),J (x.1 - x.2))
  map_zero' := by simp
  map_add' := by
    intro x y
    ext <;> simp <;> abel

lemma step_square (J : G →+ G) (x : G × G) :
    step J (step J x) = (2 • J (J x.1), 2 • J (J x.2)) := by
  simp only [step,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_add,map_sub,two_smul]
  ext <;> dsimp only <;> abel

lemma prod_cv (P Q W T : Dist G) :
    (P.prod Q).cv (W.prod T) = (P.cv W).prod (Q.cv T) := by
  apply Dist.ext
  intro u
  simp only [cv,ev_map,ev_prod,Prod.mk_add_mk]
  apply congrArg P.ev
  funext p
  exact ev_swap Q W (fun q w => T.ev (fun t => u (p+w,q+t)))

lemma prod_map {α β γ δ : Type} (X : Dist α) (Y : Dist β) (f : α → γ) (g : β → δ) :
    (X.prod Y).map (fun i => (f i.1,g i.2)) = (X.map f).prod (Y.map g) := by
  apply Dist.ext
  intro u
  simp only [ev_map,ev_prod]

lemma prod_sc (P Q : Dist G) (n : ℤ) :
    (P.prod Q).sc n = (P.sc n).prod (Q.sc n) :=
  prod_map P Q _ _

lemma prod_sym {W : Dist G} (h : W.sc (-1) = W) :
    (W.prod W).sc (-1) = W.prod W := by rw [prod_sc,h]

lemma prod_rep (W : Dist G) (n : ℕ) :
    (W.prod W).rep n = (W.rep n).prod (W.rep n) := by
  induction n with
  | zero =>
    apply Dist.ext
    intro u
    simp only [rep,ev_point,ev_prod]
    rfl
  | succ n ih =>
    simp only [rep,ih,prod_cv]

lemma step_bound (P W : Dist G) (J : G →+ G) (h : W.sc (-1) = W) :
    ((P.prod P).cv (negImage (W.prod W) (step J))).H ≤
      2 * (P.cv (negImage (W.cv W) J)).H := by
  let Z := (P.prod P).cv (negImage (W.prod W) (step J))
  have h₁ : Z.map Prod.fst = P.cv (negImage (W.cv W) J) := by
    apply Dist.ext
    intro u
    simp only [Z,cv,negImage,ev_map,ev_prod,ev_const,Prod.fst_add,Prod.fst_neg]
    rfl
  have h₂ : Z.map Prod.snd = P.cv (negImage (W.cv W) J) := by
    have he : Z.map Prod.snd = P.cv (negImage (W.cv (W.sc (-1))) J) := by
      apply Dist.ext
      intro u
      simp only [Z,cv,negImage,sc,ev_map,ev_prod,ev_const,Prod.snd_add,Prod.snd_neg,
        neg_smul,one_smul]
      simp only [step,AddMonoidHom.coe_mk,ZeroHom.coe_mk,sub_eq_add_neg]
    rwa [h] at he
  have hh := Dist.H_pair Z
  rw [h₁,h₂,← two_mul] at hh
  exact hh

end Projections.Dilate.Had
