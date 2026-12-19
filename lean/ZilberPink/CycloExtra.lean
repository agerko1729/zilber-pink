import ZilberPink.CycloSparse
import ZilberPink.CycloMoments

/-!
# Sparse expressions over an arbitrary fixed number field
-/

namespace ZilberPink.CycloSpecialization

open Polynomial
noncomputable section
open scoped NumberField

variable {E : CoeffField} [NumberField E] (P : Primitive E)

theorem exists_house (a : E) : ∃ A : ℝ, 1 ≤ A ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (a:ℂ)‖ ≤ A := by
  obtain ⟨B,hB⟩ := Finite.bddAbove_range (fun f : E →+* ℂ => ‖f a‖)
  exact ⟨max 1 B,le_max_left _ _,fun σ => (hB ⟨σ.toRingHom.comp (algebraMap E ℂ),rfl⟩).trans (le_max_right _ _)⟩

omit [NumberField E] in
theorem common_support {ι : Type} [Fintype ι] {ζ : ℂ} {b : ℕ} {a : ι → ℂ}
    (h : ∀ i, ∃ s : Finset ℕ, s.card ≤ b ∧ a i ∈ powers E ζ s) :
    ∃ s : Finset ℕ, s.card ≤ Fintype.card ι * b ∧ ∀ i, a i ∈ powers E ζ s := by
  classical
  choose S hS hS' using h
  let s := Finset.univ.biUnion S
  have hb : s.card ≤ ∑ i, (S i).card := Finset.card_biUnion_le
  refine ⟨s,hb.trans ?_,fun i => powers_mono (Finset.subset_biUnion_of_mem _ (Finset.mem_univ i)) (hS' i)⟩
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hS i)

theorem numberField {ζ : ℂ} {p : ℕ} (hp : Nat.Prime p) (hζ : IsPrimitiveRoot ζ p) :
    NumberField (field ζ) := by
  letI : FiniteDimensional ℚ (field ζ) := IntermediateField.adjoin.finiteDimensional
    ((hζ.isIntegral hp.pos).tower_top : IsIntegral ℚ ζ)
  exact NumberField.of_module_finite ℚ _

theorem Primitive.uniform_sparse (M : ℝ) :
    ∃ b : ℕ, ∀ {p : ℕ} {ζ : ℂ}, Nat.Prime p → IsPrimitiveRoot ζ p → ∀ {x : ℂ},
      x ∈ P.extend (field ζ) → IsIntegral ℤ x → (∀ σ : ℂ ≃+* ℂ, ‖σ x‖ ≤ M) →
        ∃ s : Finset ℕ, s.card ≤ b ∧ x ∈ powers E ζ s := by
  classical
  obtain ⟨q,hq⟩ := P.projector
  obtain ⟨A,hA,ha⟩ := exists_house P.a
  let H := (Module.finrank ℚ E:ℝ) * A^q.natDegree * M
  let b := ⌈4*H^2⌉₊
  refine ⟨(q.natDegree+1)*b,?_⟩
  intro p ζ hp hζ x hx hi hM
  letI := numberField hp hζ
  obtain ⟨y,he,hy⟩ := P.moments hq hx hi hA ha hM
  have hs (j : Fin (q.natDegree+1)) : ∃ s : Finset ℕ, s.card ≤ b ∧ y j ∈ powers E ζ s := by
    obtain ⟨s,hb,hs⟩ := sparse hp hζ E (hy j).1 (hy j).2.1 (hy j).2.2
    exact ⟨s,Nat.cast_le.mp (hb.trans (Nat.le_ceil _)),hs⟩
  obtain ⟨s,hs,hy⟩ := common_support hs
  refine ⟨s,by simpa only [Fintype.card_fin] using hs,?_⟩
  rw [← he]
  exact Submodule.sum_mem _ (fun j _ => (powers E ζ s).smul_mem (q.coeff j) (hy j))

end
end ZilberPink.CycloSpecialization
