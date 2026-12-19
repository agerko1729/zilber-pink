import ZilberPink.ParallelField
import ZilberPink.ParallelPlane

/-!
# A factorial bound for adjoining the punctures of a moving slice
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CoverProjection

open Set Filter PrimeChart PathCover Function Topology
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {F : M.CoverProjection (d+1)} {A : ParallelSlices F.p} (D : F.ParallelField A)
    (a : A.offsets)
open MvPolynomial PrimeChart.ArithmeticProjection Separation
open RiemannCover GaloisPacket LevelReturn Module
namespace ParallelField

theorem punctures_card : (A.line a).P.card ≤ A.f.natDegree :=
  ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)).trans_eq (A.monic.natDegree_map _)

theorem exists_puncture_field {J : CoeffField} [NumberField J] (hE : D.E ≤ J) (ha : ∀ i, a.val i ∈ J) :
    ∃ (T : SubfieldQ) (_ : FiniteDimensional ℚ T), J ≤ embedded T ∧ (∀ z ∈ (A.line a).P, InField T z) ∧
      finrank ℚ T ≤ finrank ℚ J * A.f.natDegree.factorial := by
  let L := A.line a
  have h (σ : ℂ ≃+* ℂ) (hσ : ∀ z ∈ J, σ z = z) (z : ℂ) (hz : z ∈ L.P) : σ z ∈ L.P := by
    have he (i) : L.offset i ∈ J := by
      cases i using Fin.cases
      · exact J.zero_mem
      · exact ha _
    have hp : F.p.map σ.toRingHom = F.p := by
      ext e
      rw [coeff_map]
      exact hσ _ (hE (D.base _))
    have hv : L.vector (σ z) = σ ∘ L.vector z := by
      funext i
      have hf : L.velocity i ∈ J := hE (D.dir i)
      simp only [AffineSlice.vector,Pi.add_apply,Pi.smul_apply,smul_eq_mul,comp_apply,map_add,map_mul,hσ _ (he i),hσ _ hf]
    have ht : eval (L.vector z) F.p = 0 := not_not.mp fun hn => L.valid z hn hz
    by_contra hn
    let t : punctured L.P := ⟨σ z,hn⟩
    apply (L.inc t).property
    have he := MvPolynomial.map_eval σ.toRingHom (L.vector z) F.p
    rw [hp,ht,map_zero] at he
    rw [show (L.inc t).val = σ.toRingHom ∘ L.vector z from (L.formula t).trans hv]
    exact he.symm
  obtain ⟨T,hT,h₁,h₂,hd⟩ := field_of_invariant J L.P h
  exact ⟨T,hT,h₁,h₂,hd.trans (Nat.mul_le_mul_left _ (Nat.factorial_le (punctures_card a)))⟩

end ParallelField
end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection
