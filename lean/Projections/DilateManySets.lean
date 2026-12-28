import Projections.DilateManyEntropy
import Projections.DilateGibbs

namespace Projections.Dilate.Many

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

open Projections.Dilate.Dist


open Projections.Dilate.Gibbs

theorem collision_le_entropy (P : Dist α) : -log (collision P) ≤ P.H := by
  have hp := collision_pos P
  have h := P.ev_mono (f:=fun x => log (P.raw.w x) - log (collision P))
    (g:=fun x => P.raw.w x / collision P - 1) (fun x hx => by
      rw [← log_div (P.pos x hx).ne' hp.ne']
      exact log_le_sub_one_of_pos (div_pos (P.pos x hx) hp))
  have hv : P.ev (fun x => P.raw.w x / collision P) = 1 := by
    change (∑ x ∈ P.raw.supp, P.raw.w x * (P.raw.w x / collision P)) = 1
    simp only [div_eq_mul_inv,← mul_assoc,← sq,← Finset.sum_mul]
    exact mul_inv_cancel₀ hp.ne'
  unfold ev at h hv
  rw [P.raw.avg_sub,P.raw.avg_sub,hv,P.raw.avg_const,P.raw.avg_const] at h
  rw [H_ev]
  have he : P.ev (fun x => -log (P.raw.w x)) = -P.ev (fun x => log (P.raw.w x)) := by
    simp [ev,FinProb.avg]
  linarith only [he,h]

/-- Minkowski sum of the indicated integer dilates, with one free choice
in A for every occurrence of a coefficient. -/
def sumset (w : List ℤ) (A : Finset G) :=
  (Fintype.piFinset (fun _ : Fin w.length => A)).image (lin w.get)

theorem mem_sumset {w : List ℤ} {A : Finset G} {x : G} :
    x ∈ sumset w A ↔ ∃ y : Fin w.length → G, (∀ i, y i ∈ A) ∧ ∑ i, w.get i • y i = x := by
  simp only [sumset,mem_image,Fintype.mem_piFinset,lin]

theorem roll_support (w : List ℤ) {A : Finset G} (hA : A.Nonempty) :
    (roll (Dist.uniform A hA) (point 0) w).raw.supp = sumset w A := by
  rw [← primal_roll,primal]
  ext x
  simp only [Dist.mem_map,mem_iid,mem_sumset,lin]
  rfl

theorem log_size (w : List ℤ) {A : Finset G} (hA : A.Nonempty) :
    log (sumset w A).card ≤ (roll (Dist.uniform A hA) (point 0) w).H +
      w.length * spread A := by
  rw [← roll_support _ hA]
  exact (roll_card A hA w).trans (add_le_add (collision_le_entropy _) le_rfl)

theorem to_power (w : List ℤ) {A : Finset G} (hA : A.Nonempty)
    {c : ℝ} (ht : log (sumset w A).card ≤ log A.card + c * spread A) :
    ((sumset w A).card:ℝ) ≤ (A.card:ℝ) * ((dilates 1 1 A A).card / (A.card:ℝ)) ^ c := by
  have hp : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr hA
  have hd : 0 < ((dilates 1 1 A A).card : ℝ) := by
    exact_mod_cast card_pos.mpr (dilates_nonempty hA hA 1 1)
  obtain ⟨x,hx⟩ := hA
  have hne : (sumset w A).Nonempty := ⟨_,mem_sumset.mpr ⟨fun _ => x,fun _ => hx,rfl⟩⟩
  have hy : 0 < ((sumset w A).card:ℝ) := by exact_mod_cast card_pos.mpr hne
  have hr := div_pos hd hp
  apply (log_le_log_iff hy (by positivity)).mp
  rw [log_mul hp.ne' (rpow_pos_of_pos hr _).ne',log_rpow hr,log_div hd.ne' hp.ne']
  exact ht

theorem cardinality (w : List ℤ) {A : Finset G} (hA : A.Nonempty)
    {r j : ℕ} {x : ℝ} (hr : fits r w) (hj : w.length ≤ 2^j) (hx : 0 < x) :
    ((sumset w A).card:ℝ) ≤ (A.card:ℝ) * ((dilates 1 1 A A).card / (A.card:ℝ)) ^
      (w.length + budget w.length r j x : ℝ) := by
  apply to_power w hA
  have he := entropy_sum (Dist.uniform A hA) w hr hj hx
  rw [H_uniform] at he
  have hd := mul_le_mul_of_nonneg_left (d_uniform A hA) (budget_nn w.length r j hx)
  linarith only [he,hd,log_size w hA]

end
end Projections.Dilate.Many

