import Projections.DilateSetsUpper

/-! # Sharpness from the product of two intervals -/
noncomputable section
namespace Projections.Dilate
open ExactShin Real Finset Projections.Dilate.Dist
open scoped Classical
variable {G : Type} [AddCommGroup G]

lemma elements {A B : Finset G} {a b : ℤ} {z : G} (h : z ∈ dilates a b A B) :
    ∃ x ∈ A, ∃ y ∈ B, a • x + b • y = z := by
  obtain ⟨⟨x,y⟩,hm,he⟩ := mem_image.mp h
  exact ⟨x,(mem_product.mp hm).1,y,(mem_product.mp hm).2,he⟩

lemma full_card {A B : Finset G} {a b : ℤ}
    (h : Set.InjOn (fun p : G × G => a • p.1 + b • p.2) ↑(A ×ˢ B)) :
    (dilates a b A B).card = A.card * B.card := by
  rw [dilates,card_image_of_injOn h,card_product]

def interval (H : ℕ) := Ico (0:ℤ) H

@[simp] lemma card_interval (H : ℕ) : (interval H).card = H := by simp [interval]

lemma interval_nonempty {H : ℕ} (h : 1 ≤ H) : (interval H).Nonempty :=
  card_pos.mp (by rw [card_interval]; exact h)

lemma interval_sum {H : ℕ} (h : 1 ≤ H) :
    dilates 1 1 (interval H) (interval H) = interval (2*H-1) := by
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,y,hy,rfl⟩ := elements hz
    simp only [interval,mem_Ico] at hx hy
    simp only [interval,mem_Ico,one_smul]
    omega
  intro hz
  simp only [interval,mem_Ico] at hz
  have hx : min z (H-1) ∈ interval H := by simp only [interval,mem_Ico]; omega
  have hy : z-min z (H-1) ∈ interval H := by simp only [interval,mem_Ico]; omega
  simpa using mem_sums hx hy

private lemma separated {H : ℕ} {a b x y u v : ℤ}
    (hc : Nat.Coprime a.natAbs b.natAbs)
    (hx : x ∈ interval H) (hu : u ∈ interval H) (hb : H ≤ b.natAbs)
    (he : a*x+b*y = a*u+b*v) : x = u := by
  have hd : b ∣ a*(x-u) := ⟨v-y, by linear_combination he⟩
  have hn := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_mul] at hn
  have hf := hc.symm.dvd_of_dvd_mul_left hn
  by_contra hne
  have hl := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)) hf
  simp only [interval,mem_Ico] at hx hu
  omega

lemma interval_injective {a b : ℤ} {H : ℕ}
    (hc : Nat.Coprime a.natAbs b.natAbs) (hH : max a.natAbs b.natAbs = H) :
    Set.InjOn (fun p : ℤ × ℤ => a • p.1 + b • p.2)
      ↑(interval H ×ˢ interval H) := by
  rintro ⟨x,y⟩ hp ⟨u,v⟩ hq he
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  obtain ⟨hu,hv⟩ := mem_product.mp hq
  simp only [zsmul_eq_mul,Int.cast_id] at he
  by_cases hz : H = 1
  · simp only [interval,mem_Ico] at hx hy hu hv
    simp only [Prod.mk.injEq]
    omega
  have ha : a ≠ 0 := by
    intro h
    subst a
    simp at hc hH
    omega
  have hb : b ≠ 0 := by
    intro h
    subst b
    simp at hc hH
    omega
  rcases le_max_iff.mp hH.ge with hm|hm
  · have h := separated hc.symm hy hv hm (by rw [add_comm,add_comm (b*v),he])
    change y = v at h
    rw [h] at he
    exact Prod.ext (mul_left_cancel₀ ha (add_right_cancel he)) h
  have h := separated hc hx hu hm he
  change x = u at h
  rw [h] at he
  exact Prod.ext h (mul_left_cancel₀ hb (add_left_cancel he))

theorem interval_image {a b : ℤ} {H : ℕ}
    (hc : Nat.Coprime a.natAbs b.natAbs) (hH : max a.natAbs b.natAbs = H) :
    (dilates a b (interval H) (interval H)).card = H^2 := by
  rw [full_card (interval_injective hc hH),card_interval,pow_two]

end Projections.Dilate
