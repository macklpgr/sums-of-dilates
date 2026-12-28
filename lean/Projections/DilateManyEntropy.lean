import Projections.DilateManyOptimum

namespace Projections.Dilate.Many

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

open Projections.Dilate.Dist


def budget (k r j : ℕ) (x : ℝ) : ℝ := 40*k + 3*k*j/x + (6*j+42*r)*exp x

theorem budget_nn (k r j : ℕ) {x : ℝ} (hx : 0 < x) : 0 ≤ budget k r j x := by
  unfold budget
  positivity

theorem uniform_roll (P : Dist G) (w : List ℤ) :
    mix P (w.map fun a => (a,P)) = roll P P w ∧
    cost P (w.map fun a => (a,P)) = w.length * d P P := by
  induction w with
  | nil => simp [mix,cost,fee,roll]
  | cons a w ih =>
    obtain ⟨he,hf⟩ := ih
    rw [List.map_cons,List.length_cons,Nat.cast_succ,mix,roll,he]
    refine ⟨rfl,?_⟩
    change d P P + cost P _ = _
    rw [hf]
    ring

theorem entropy (P : Dist G) (w : List ℤ) {r j : ℕ} {x : ℝ}
    (hr : fits r w) (hj : w.length ≤ 2^j) (hx : 0 < x) :
    (roll P P w).H ≤ P.H + budget w.length r j x * d P P := by
  rcases w with _|⟨a,w⟩
  · exact le_add_of_nonneg_right (mul_nonneg (budget_nn _ _ _ hx) (d_nonneg P P))
  let v := a::w
  obtain ⟨he,hp⟩ := uniform_roll P v
  have h : small r (v.map fun t => (t,P)) := by
    intro z hz
    obtain ⟨a',ha,rfl⟩ := List.mem_map.mp hz
    exact hr a' ha
  have ht := opt_spec P (List.length_map _) h
  rw [gain,he,hp] at ht
  have h' : v.length*opt v.length r ≤ budget v.length r j x := opt_bound (by simp) hj r hx
  have e := mul_le_mul_of_nonneg_right h' (d_nonneg P P)
  change (roll P P v).H ≤ P.H + budget v.length r j x * d P P
  linarith only [ht,e]

theorem entropy_sum (P : Dist G) (w : List ℤ) {r j : ℕ} {x : ℝ}
    (hr : fits r w) (hj : w.length ≤ 2^j) (hx : 0 < x) :
    (roll P (point 0) w).H ≤ P.H + budget w.length r j x * d P P := by
  refine le_trans ?_ (entropy P w hr hj hx)
  simpa only [← roll_left,cv_zero] using H_cv_right P (roll P (point 0) w)

theorem compare (P : Dist G) {r j : ℕ} {l : Terms G} {x : ℝ}
    (hr : small r l) (hj : l.length ≤ 2^j) (hx : 0 < x) :
    l.length * gain P l ≤ budget l.length r j x * cost P l := by
  rcases l with _|⟨z,l⟩
  · simp [cost,fee]
  have h := mul_le_mul_of_nonneg_left (opt_spec P rfl hr) (Nat.cast_nonneg (z::l).length :
    (0:ℝ) ≤ (z::l).length)
  rw [← mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_right (opt_bound (by simp) hj r hx) (cost_nn _ _))

end
end Projections.Dilate.Many

