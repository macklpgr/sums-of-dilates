import Projections.DilateHadPairs

/-! # A Hadamard bound obtained by recursively doubling the group -/
noncomputable section
namespace Projections.Dilate.Had
open Projections.Dilate.Dist ExactShin
open scoped Classical
variable {G : Type} [AddCommGroup G]

def scaled (J : G →+ G) (k : ℕ) : G →+ G :=
  ((2:ℤ)^k) • (J.comp J)

lemma step_scale (J : G →+ G) (k : ℕ) (x : G × G) :
    scaled (step J) k x = (scaled J (k+1) x.1, scaled J (k+1) x.2) := by
  simp only [scaled,AddMonoidHom.smul_apply,AddMonoidHom.comp_apply,step_square,pow_succ,
    Prod.smul_mk,mul_smul]
  simp [two_smul]

lemma step_output (W : Dist G) (J : G →+ G) (k : ℕ) :
    ((W.prod W).cv (negImage (W.prod W) (scaled (step J) k))).H =
      2 * (W.cv (negImage W (scaled J (k+1)))).H := by
  have he : negImage (W.prod W) (scaled (step J) k) =
      (negImage W (scaled J (k+1))).prod (negImage W (scaled J (k+1))) := by
    unfold negImage
    rw [← prod_map]
    simp only [step_scale,Prod.neg_mk]
  rw [he,prod_cv,H_prod,two_mul]

lemma iterative (W : Dist G) (h : W.sc (-1) = W) (J : G →+ G) (k : ℕ) :
    (W.cv (negImage W (scaled J k))).H + W.H ≤
      2 * (W.cv (negImage (W.rep (2^k)) J)).H := by
  induction k generalizing G with
  | zero =>
    rw [scaled,pow_zero,one_smul,pow_zero,rep_one]
    exact triple W J
  | succ k ih =>
    have h₀ := ih (W.prod W) (prod_sym h) (step J)
    rw [step_output,H_prod,prod_rep] at h₀
    have hs : (W.rep (2^k)).sc (-1) = W.rep (2^k) := by rw [sc_rep,h]
    have hf := step_bound W (W.rep (2^k)) J hs
    rw [pow_succ, Nat.mul_two,rep_add]
    linarith only [h₀,hf]

end Projections.Dilate.Had

namespace Projections.Dilate
open Had Projections.Dilate.Dist
variable {G : Type} [AddCommGroup G]

theorem hadamard (W : Dist G) (h : W.sc (-1) = W) (k : ℕ) :
    (W.cv (W.sc (-(2:ℤ)^k))).H - W.H ≤
      2 * ((W.rep (2^k+1)).H - W.H) := by
  have h₀ := iterative W h (AddMonoidHom.id G) k
  have hs : negImage (W.rep (2^k)) (AddMonoidHom.id G) = W.rep (2^k) := by
    have ha : (W.rep (2^k)).sc (-1) = W.rep (2^k) := by rw [sc_rep,h]
    simpa only [negImage,sc,AddMonoidHom.id_apply,neg_smul,one_smul] using ha
  have he : negImage W (scaled (AddMonoidHom.id G) k) = W.sc (-(2:ℤ)^k) := by
    simp only [negImage,scaled,sc,AddMonoidHom.smul_apply,AddMonoidHom.comp_apply,
      AddMonoidHom.id_apply,neg_smul]
  rw [hs,he,cv_comm W (W.rep _),← rep_succ] at h₀
  linarith only [h₀]

end Projections.Dilate
