import ZilberPink.ParallelEquations
import ZilberPink.ParallelPunctures

/-!
# A common number field for the fixed parallel family
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CoverProjection

open Set Filter PrimeChart PathCover Function Topology
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    (F : M.CoverProjection (d+1)) (A : ParallelSlices F.p)
open MvPolynomial PrimeChart.ArithmeticProjection Separation

structure ParallelField where
  E : CoeffField
  [number : NumberField E]
  D : Finset (Pol (n+1))
  equations : ∀ v, v ∈ range (F.position A) ↔ eval v F.pole ≠ 0 ∧ ∀ p ∈ D, eval v p = 0
  coeff : ∀ p ∈ D, ∀ e, p.coeff e ∈ E
  base : ∀ e, F.p.coeff e ∈ E
  dir : ∀ i, A.v i ∈ E
  shift : ∀ i e, (F.shift A i).coeff e ∈ E
  pole : ∀ e, F.pole.coeff e ∈ E

attribute [instance] ParallelField.number

private def coeffs {m : ℕ} (q : Pol m) : Finset ℂ := insert 0 (q.support.image q.coeff)

private theorem coeff_mem {m : ℕ} (q : Pol m) (e) : q.coeff e ∈ coeffs q := by
  by_cases h : e ∈ q.support
  · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h)
  rw [notMem_support_iff.mp h]
  exact Finset.mem_insert_self ..

private theorem coeff_alg {m : ℕ} {q : Pol m} (h : Algebraic q) : ∀ z ∈ coeffs q, IsAlgebraic ℚ z := by
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact isAlgebraic_zero
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
  exact h i

variable {F}

theorem Arithmetic.exists_parallelField {hM : M.StableOverAlgebraics} (hF : F.Arithmetic hM) :
    Nonempty (F.ParallelField A) := by
  classical
  obtain ⟨D,hD,he⟩ := hF.position_equations A
  let H := insert F.pole (D ∪ Finset.univ.image (F.shift A))
  have hH : ∀ p ∈ H, Algebraic p := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hF.algebraic_pole
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hD _ hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact hF.algebraic_shift A i
  let S := (H.biUnion coeffs ∪ coeffs F.p) ∪ Finset.univ.image A.v
  have hS : ∀ z ∈ S, IsAlgebraic ℚ z := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨p,hp,hz⟩ := Finset.mem_biUnion.mp hz
        exact coeff_alg (hH _ hp) _ hz
      exact coeff_alg hF.1 _ hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact A.algebraic i
  let E := IntermediateField.adjoin ℚ (S : Set ℂ)
  letI : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin (fun z hz => (hS z hz).isIntegral)
  letI : NumberField E := NumberField.of_module_finite ℚ _
  have hs {z} (hz : z ∈ S) : z ∈ E := IntermediateField.subset_adjoin ℚ _ hz
  have ht (p) (hp : p ∈ H) (e) : p.coeff e ∈ E :=
    hs (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p,hp,coeff_mem _ _⟩)))
  exact ⟨⟨E,D,he,fun p hp => ht _ (by simp [H,hp]),fun e => hs (by simp [S,coeff_mem]),
    fun i => hs (by simp [S]),fun i => ht _ (by simp [H]),ht _ (by simp [H])⟩⟩

end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection
