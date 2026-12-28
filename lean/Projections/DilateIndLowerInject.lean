import Projections.DilateIndLowerVariance

/-! # Exact target entropy throughout the doubling construction -/
noncomputable section
namespace Projections.Dilate.IndLower
open ExactShin Real Finset Projections.Dilate.Dist
open scoped Classical

lemma cv_map (P : Dist ℤ) (a b : ℤ) :
    (P.sc a).cv (P.sc b) = (P.prod P).map (fun t => a • t.1 + b • t.2) := by
  ext f
  simp only [ev_cv,ev_sc,ev_map,ev_prod]

theorem inject_entropy {a b : ℤ} {H : ℕ}
    (hc : Nat.Coprime a.natAbs b.natAbs) (hH : max a.natAbs b.natAbs = H)
    (P : Dist ℤ) (h : P.raw.supp ⊆ interval H) :
    ((P.sc a).cv (P.sc b)).H = P.H + P.H := by
  rw [cv_map,← H_prod]
  refine le_antisymm (H_map_le _ _) ?_
  rw [H_map]
  apply ent_le_of_factor (f:=id)
  intro x hx y hy he
  exact interval_injective hc hH (product_subset_product h h hx) (product_subset_product h h hy) he

lemma dyadic_supp (P : Dist ℤ) {N : ℕ} (h : P.raw.supp ⊆ interval N) (j : ℕ) :
    (dyadic P j).raw.supp ⊆ interval (2^j*N) := by
  induction j with
  | zero => simpa only [dyadic,pow_zero,one_mul] using h
  | succ j ih =>
    intro x hx
    rw [dyadic,cv,Dist.mem_map] at hx
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := hx
    obtain ⟨ha,hb⟩ := mem_prod.mp hab
    have h₁ := ih ha
    have h₂ := ih hb
    rw [pow_succ',mul_assoc]
    simp only [interval,mem_Ico] at h₁ h₂ ⊢
    omega

lemma dyadic_increasing (P : Dist ℤ) (j : ℕ) : P.H ≤ (dyadic P j).H := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact ih.trans (H_cv_left _ _)

theorem dyadic_gain {a b : ℤ} {H N : ℕ} {C : ℝ}
    (hc : Nat.Coprime a.natAbs b.natAbs) (hH : max a.natAbs b.natAbs = H)
    (h : ∀ P : Dist ℤ, ((P.sc a).cv (P.sc b)).H ≤ P.H + C*d P P)
    (P : Dist ℤ) (hs : P.raw.supp ⊆ interval N) (k : ℕ) (hk : 2^k*N ≤ H) :
    (k:ℝ) * P.H ≤ C * ((dyadic P k).H - P.H) := by
  induction k with
  | zero => simp only [dyadic,Nat.cast_zero,zero_mul,sub_self,mul_zero,le_refl]
  | succ k ih =>
    rw [pow_succ',mul_assoc] at hk
    have hh : 2^k*N ≤ H := by omega
    have hm : (dyadic P k).raw.supp ⊆ interval H := by
      intro x hx
      have hw := dyadic_supp P hs k hx
      simp only [interval,mem_Ico] at hw ⊢
      omega
    have he := h (dyadic P k)
    rw [inject_entropy hc hH _ hm,d,M,add_self_div_two] at he
    rw [dyadic,Nat.cast_succ]
    linarith only [ih hh,he,dyadic_increasing P k]

end Projections.Dilate.IndLower
