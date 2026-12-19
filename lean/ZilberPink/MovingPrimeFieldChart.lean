import ZilberPink.MovingPrimeFieldDescent
import ZilberPink.ReachableSample
import ZilberPink.DiskHeightCover

/-!
# A regular point over the coefficient field determines its whole component over that field
-/

namespace ZilberPink.Precision.Locus

open Filter Coordinates MvPolynomial PrimeChart Separation Set Metric
open scoped Topology
noncomputable section

variable {n : ℕ} {p : PolyField n} {s : Finset (Fin n)} {x y : Vec n} {U : Set (Vec n)}
open DiskMoments.FieldCover

theorem Chart.invariant_of_field (A : Chart s p x) (hz : ∀ i ∈ s, eval x (p i) = 0)
    (E : CoeffField) (hx : ∀ i, x i ∈ E) (hp : ∀ i ∈ s, ∀ e, (p i).coeff e ∈ E)
    (σ : ℂ ≃+* ℂ) (hσ : ∀ b : E, σ (b:ℂ) = b) {v : Vec n} (hv : v ∈ PrimeChart.locus A.prime) :
    σ ∘ v ∈ PrimeChart.locus A.prime := by
  let P := PrimeSpectrum.comap (MvPolynomial.map σ.symm.toRingHom) A.prime
  have he : σ ∘ x = x := funext fun i => hσ ⟨x i,hx i⟩
  have hm : x ∈ PrimeChart.locus P := by
    intro q hq
    have h := A.center_mem (q.map σ.symm.toRingHom) hq
    rw [← he,RationalEquations.eval_comp_aut,h,map_zero]
  have hr (i) (hi : i ∈ s) : p i ∈ P.asIdeal := by
    have he : (p i).map σ.symm.toRingHom = p i := by
      ext e
      rw [coeff_map]
      exact σ.injective ((σ.apply_symm_apply _).trans (hσ ⟨_,hp i hi e⟩).symm)
    change (p i).map σ.symm.toRingHom ∈ A.prime.asIdeal
    rw [he]
    exact A.row_mem hz hi
  have hi := A.prime_le hz hm hr
  intro q hq
  rw [RationalEquations.eval_comp_aut,hv _ (hi hq),map_zero]

theorem Chart.defined_over_field (A : Chart s p x) (hz : ∀ i ∈ s, eval x (p i) = 0)
    (E : CoeffField) [NumberField E] (hx : ∀ i, x i ∈ E) (hp : ∀ i ∈ s, ∀ e, (p i).coeff e ∈ E)
    (F : CoeffField) (hF : E ≤ F) :
    Affine.relClosure F (PrimeChart.locus A.prime) = PrimeChart.locus A.prime ∧
      Affine.Zeros F A.prime = PrimeChart.locus A.prime := by
  have ht : Affine.relClosure F (PrimeChart.locus A.prime) ⊆ PrimeChart.locus A.prime := by
    intro w hw q hq
    by_contra hn
    obtain ⟨p,hp',he⟩ := RationalEquations.exists_numberField_separator E
      (fun σ hσ _ hv => A.invariant_of_field hz E hx hp σ hσ hv) (fun _ h => h _ hq) hn
    exact he (Affine.transfer E hF hw p hp')
  refine ⟨Subset.antisymm ht (fun w hw _ h => h w hw),Subset.antisymm ?_ ?_⟩
  · exact fun w hw => ht (Affine.contracted F _ ⟨_,A.center_mem⟩ hw)
  intro w hw q hq
  rw [eval₂_eq_eval_map]
  exact hw _ hq

end
end ZilberPink.Precision.Locus
