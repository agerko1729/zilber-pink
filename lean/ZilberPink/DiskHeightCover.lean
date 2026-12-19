import ZilberPink.DiskHeightRealization
import ZilberPink.DiskHeightTuple
import ZilberPink.DiskCoverLift
import ZilberPink.DiskCoverDegree

/-!
# A height approximation criterion on a complex affine prime

Arithmetically it suffices to sample finite lists of tuple heights on
the coordinate ring over the chosen constants. Open tests select
individual sheets inside the common zero set of the contracted ideal.
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction Separation
noncomputable section

namespace FieldCover

namespace Affine
open FunctionField MvPolynomial
variable {n q : ℕ} (E : CoeffField) (P : PrimeChart.Spec q)

open Heights

def Zeros : Set (Vec q) := {v | ∀ p ∈ ideal E P, eval₂ (algebraMap E ℂ) v p = 0}

theorem generic_mem {v : Vec q} (h : Generic E P v) : v ∈ Zeros E P := fun p hp => (h p).mpr hp

theorem map_mem (σ : Ring E P →+* ℂ) (h : σ.comp (algebraMap E (Ring E P)) = algebraMap E ℂ) :
    σ ∘ coord E P ∈ Zeros E P := by
  let f : Ring E P →ₐ[E] ℂ := { __ := σ, commutes' := DFunLike.congr_fun h }
  intro p hp
  change eval₂ (algebraMap E ℂ) (f ∘ coord E P) p = 0
  rw [eval_coords,show mk E P p = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hp,map_zero]

open Cardinal in
theorem countable_ring [NumberField E] : Countable (Ring E P) := by
  have : Countable E := (Module.finBasis ℚ E).equivFun.injective.countable
  have : Countable (Poly E q) := mk_le_aleph0_iff.mp
    (MvPolynomial.cardinalMk_le_max.trans (max_le (max_le mk_le_aleph0 mk_le_aleph0) le_rfl))
  exact (Ideal.Quotient.mk_surjective (I:=ideal E P)).countable

variable (π : Fin n → Fin q) {U : Set (Vec n)}

def HeightSampling : Prop :=
  ∀ (A : Algebra (K n) (Ext E P)), letI := A
    Projects E P π → FiniteDimensional (K n) (Ext E P) →
      ∀ M : Distribution n, ∃ S : System M (Ext E P), Heights.Samples S (up E P)

theorem sheet [Algebra (K n) (Ext E P)] [FiniteDimensional (K n) (Ext E P)] (h : Projects E P π)
    {W : Set (Vec q)} (hw : ∀ z ∈ U, ∃ v ∈ PrimeChart.locus P ∩ W, v ∘ π = z) :
    Sheet (up E P) (algebraMap E (Ring E P)) (coord E P) π W U := by
  intro z hz θ hθ
  obtain ⟨v,⟨hv,hw'⟩,rfl⟩ := hw z hz
  obtain ⟨σ,hσ,h₁,h₂⟩ := Projects.lift E P h hv θ hθ
  refine ⟨σ,hσ,RingHom.ext h₁,?_,?_⟩
  · exact h₂.symm ▸ hw'
  exact congrArg (fun w => w ∘ π) h₂

variable [NumberField E] {ι : Type} [Finite ι] [Nonempty ι]

theorem realizes {i : E} (hi : (i:ℂ) = Complex.I) (h : HeightSampling E P π) (T W : ι → Set (Vec q))
    (ho : IsOpen U) (hne : U.Nonempty) (hw : ∀ j, IsOpen (W j))
    (hl : ∀ j z, z ∈ U → ∃ v ∈ PrimeChart.locus P ∩ W j, v ∘ π = z)
    (ht : ∀ j v, v ∈ Zeros E P → v ∈ W j → v ∘ π ∈ U → v ∈ T j) (d : ℕ)
    (hc : ∀ z ∈ U, ∃ s : Finset (Vec q), s.card ≤ d ∧ ∀ v, Generic E P v → v ∘ π = z → v ∈ s) :
    ∃ b, 0 < b ∧ b ≤ Module.finrank ℚ E * d ∧ Realizes E T π U b := by
  classical
  have hp (z) (hz : z ∈ U) : ∃ v ∈ PrimeChart.locus P, v ∘ π = z := by
    obtain ⟨v,hv,he⟩ := hl (Classical.arbitrary ι) z hz
    exact ⟨v,hv.1,he⟩
  obtain ⟨a,hp,hf,hb⟩ := exists_field E P π ho hne hp d hc
  letI := a
  letI := hf
  have := countable_ring E P
  refine ⟨Module.finrank (K n) (Ext E P),Module.finrank_pos,hb,?_⟩
  refine realizes_of_samples (up E P) (algebraMap E (Ring E P)) (coord E P) π hi T W
    (fun j => (Projects.point E P hp j).symm) hw (fun j => sheet E P π hp (hl j)) ?_ (h a hp hf)
  exact fun j σ hσ hw' hz => ht j _ (map_mem E P σ hσ) hw' hz

end Affine
end FieldCover
end
end ZilberPink.Precision.DiskMoments
