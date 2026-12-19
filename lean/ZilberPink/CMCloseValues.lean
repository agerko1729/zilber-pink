import ZilberPink.CMSquareGap
import ZilberPink.CMOrbitBounds

/-!
# Distinct singular moduli with subquadratic differences
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

def CloseValues (C : ℝ) (k m : ℕ) (x y : ℂ) : Prop :=
  jInvariant x ≠ jInvariant y ∧
    ‖jInvariant x - jInvariant y‖^2 ≤ C*((m:ℝ)^k + ‖jInvariant x‖ + ‖jInvariant y‖)

theorem CloseValues.symm {C : ℝ} {k m : ℕ} {x y : ℂ} (h : CloseValues C k m x y) : CloseValues C k m y x :=
  ⟨h.1.symm,by rw [norm_sub_rev,add_right_comm]; exact h.2⟩

/-- After the cutoff, no different modular value of smaller or equal
index can satisfy the difference bound with a principal value. -/
theorem not_close_principal (C : ℝ) (hC : 0 ≤ C) (k : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ x, jInvariant x = Delta.J (CM.principal m) + 768 →
      ∀ y ∈ exceptional, discIndex y ≤ m → ¬ CloseValues C k m x y := by
  filter_upwards [Delta.principal_square_gap 768 C hC k] with m hm
  rintro x hx y hy hle ⟨he,hb⟩
  have h := mem_discIndex hy
  have hr := Delta.J_patch _ (Patch.covers hy.1 hy.2.1)
  rw [hx,← hr] at he hb
  rw [add_sub_add_right_eq_sub] at hb
  exact (hm _ hle _ (CM.primitivePoints_subset _ h.2) (fun hz => he (by rw [hz]))).not_ge hb

theorem close_index_bound (C : ℝ) (hC : 0 ≤ C) (k : ℕ) :
    ∃ B : ℕ, ∀ S : Set ℂ, S.Finite → S ⊆ exceptional →
      (∀ (σ : ℂ ≃+* ℂ) x, x ∈ S → σ x ∈ S) →
      (∀ m, (∀ y ∈ S, discIndex y ≤ m) → ∀ x ∈ S, ∃ y ∈ S, CloseValues C k m x y) →
      ∀ x ∈ S, discIndex x ≤ B := by
  classical
  obtain ⟨B,hB⟩ := eventually_atTop.mp (not_close_principal C hC k)
  refine ⟨B,fun S hf hE hσ hu x hx => ?_⟩
  obtain ⟨z,hz,hm⟩ := hf.toFinset.exists_max_image discIndex ⟨x,hf.mem_toFinset.mpr hx⟩
  have he := hf.mem_toFinset.mp hz
  have hmax (y : ℂ) (hy : y ∈ S) := hm y (hf.mem_toFinset.mpr hy)
  apply (hmax x hx).trans
  by_contra! hd
  obtain ⟨σ,ht⟩ := conjugate_dominant (hE he)
  obtain ⟨y,hy,hq⟩ := hu _ hmax (σ z) (hσ σ z he)
  exact hB _ hd.le _ ht y (hE hy) (hmax y hy) hq
end
end ZilberPink.Legendre
