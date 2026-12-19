import ZilberPink.RiemannArithmeticMatches
import ZilberPink.ComplexRational
import Mathlib.FieldTheory.Galois.Profinite

namespace ZilberPink.RiemannCover

open PathCover Function Set Filter
open scoped Topology
noncomputable section

variable {P Q R : Finset ℂ} {n m : ℕ}

abbrev Kbar := algebraicClosure ℚ ℂ
abbrev GalQ := Kbar ≃ₐ[ℚ] Kbar

def Extends (σ : ℂ ≃+* ℂ) (g : GalQ) : Prop := ∀ a : Kbar, σ a.val = (g a).val

theorem Extends.mul {σ τ : ℂ ≃+* ℂ} {g k : GalQ} (hs : Extends σ g) (ht : Extends τ k) :
    Extends (σ * τ) (g * k) := fun a => (congrArg σ (ht a)).trans (hs (k a))

theorem Extends.inv {σ : ℂ ≃+* ℂ} {g : GalQ} (h : Extends σ g) : Extends σ⁻¹ g⁻¹ := by
  intro a
  apply σ.injective
  change σ (σ.symm a.val) = σ (g.symm a).val
  rw [σ.apply_symm_apply,h,g.apply_symm_apply]

theorem galois_eventually_eq (a : Kbar) (g : GalQ) : ∀ᶠ k in 𝓝 g, k a = g a := by
  haveI : IsAlgClosure ℚ Kbar := algebraicClosure.isAlgClosure ℚ ℂ
  have ht : {s : GalQ | s a = a} ∈ 𝓝 (1 : GalQ) :=
    (stabilizer_isOpen_of_isIntegral (K := ℚ) a).mem_nhds rfl
  have h : Tendsto (fun k : GalQ => g⁻¹ * k) (𝓝 g) (𝓝 1) := by
    simpa only [inv_mul_cancel] using (continuous_const_mul g⁻¹).tendsto g
  filter_upwards [h ht] with k hk
  exact g.symm_apply_eq.mp hk

/-- The subgroup of the absolute Galois group preserving the pointed plane. -/
def galoisGroup (z : punctured P) : Subgroup GalQ where
  carrier := {g | ∃ σ : baseAut z, Extends σ.val g}
  one_mem' := ⟨1,fun _ => rfl⟩
  mul_mem' hs ht := by
    obtain ⟨σ,hσ⟩ := hs
    obtain ⟨τ,hτ⟩ := ht
    exact ⟨σ*τ,hσ.mul hτ⟩
  inv_mem' hs := by obtain ⟨σ,hσ⟩ := hs; exact ⟨σ⁻¹,hσ.inv⟩

variable {z : punctured P} (hP : ∀ a ∈ P, IsAlgebraic ℚ a) (hz : IsAlgebraic ℚ z.val)
include hP hz

theorem mem_galoisGroup (g : GalQ) : g ∈ galoisGroup z ↔
    (∀ a : Kbar, a.val = z.val → (g a).val = z.val) ∧
    (∀ a : Kbar, a.val ∈ P ↔ (g a).val ∈ P) := by
  constructor
  · rintro ⟨σ,hσ⟩
    exact ⟨fun a he => by rw [← hσ,he,σ.property.1],fun a => by rw [← hσ]; exact σ.property.2 _⟩
  rintro ⟨ha,hb⟩
  obtain ⟨σ,hσ⟩ := extend_to_complex g.toRingEquiv
  change Extends σ g at hσ
  have h : σ ∈ baseAut z := by
    let w : Kbar := ⟨_,mem_algebraicClosure_iff.mpr hz⟩
    refine ⟨(hσ w).trans (ha w rfl),fun x => ?_⟩
    by_cases hx : IsAlgebraic ℚ x
    · let a : Kbar := ⟨x,mem_algebraicClosure_iff.mpr hx⟩
      change a.val ∈ P ↔ σ a.val ∈ P
      rw [hσ]
      exact hb a
    have h₁ : x ∉ P := fun ht => hx (hP _ ht)
    have h₂ : σ x ∉ P := by
      intro ht
      have he : IsAlgebraic ℚ (σ.symm (σ x)) := IsAlgebraic.algHom σ.symm.toRingHom.toRatAlgHom (hP _ ht)
      rw [σ.symm_apply_apply] at he
      exact hx he
    exact iff_of_false h₁ h₂
  exact ⟨⟨σ,h⟩,hσ⟩

theorem isOpen_galoisGroup : IsOpen (galoisGroup z : Set GalQ) := by
  classical
  let K : Set Kbar := Subtype.val ⁻¹' (insert z.val (P : Set ℂ))
  have hk : K.Finite := (P.finite_toSet.insert _).preimage Subtype.val_injective.injOn
  have he : ∀ᶠ g in 𝓝 (1 : GalQ), ∀ a ∈ K, g a = a :=
    (eventually_all_finite hk).mpr fun a _ => galois_eventually_eq a 1
  apply Subgroup.isOpen_of_mem_nhds
  filter_upwards [he] with g hg
  refine (mem_galoisGroup hP hz g).mpr ⟨fun a ha => ?_,fun a => ⟨fun ha => ?_,fun ha => ?_⟩⟩
  · rwa [hg a (Or.inl ha)]
  · rwa [hg a (Or.inr ha)]
  have ht : g a = a := g.injective (hg (g a) (Or.inr ha))
  rwa [ht] at ha

theorem finiteIndex_galoisGroup : (galoisGroup z).FiniteIndex := by
  haveI : IsAlgClosure ℚ Kbar := algebraicClosure.isAlgClosure ℚ ℂ
  haveI : IsGalois ℚ Kbar := ⟨⟩
  haveI := (galoisGroup z).quotient_finite_of_isOpen (isOpen_galoisGroup hP hz)
  exact Subgroup.finiteIndex_of_finite_quotient

end
end ZilberPink.RiemannCover
