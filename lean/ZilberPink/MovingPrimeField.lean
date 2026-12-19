import ZilberPink.MovingPrimeFieldChart

/-!
# A field of subpower degree defining the whole moving complex prime
-/

namespace ZilberPink.Precision.Locus

open Filter Coordinates MvPolynomial PrimeChart Separation RealSampling
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x y : ℕ → Vec n} {P : ℕ → Finset (JetRing (n+n))}
open DiskMoments.FieldCover

theorem MaximalSystem.exists_defining_field (N : MaximalSystem L u x) (hu : Tendsto u (L : Filter ℕ) atTop) :
    ∃ d : ℕ → ℕ, Subpower L d u ∧ ∀ᶠ a in (L : Filter ℕ),
      ∃ (E : CoeffField) (_ : NumberField E), Gaussian.field ≤ E ∧ Module.finrank ℚ E ≤ d a ∧
      (∀ i e, (N.p a i).coeff e ∈ E) ∧
      ∀ F : CoeffField, E ≤ F → Affine.relClosure F (PrimeChart.locus (N.prime a)) = PrimeChart.locus (N.prime a) ∧
        Affine.Zeros F (N.prime a) = PrimeChart.locus (N.prime a) := by
  have hz : LowHeightList L u (fun _ => (∅ : Finset (JetRing (n+n)))) :=
    lowHeightList_of_tests hu (subpower_const hu 1) (.of_forall fun _ => by simp)
  obtain ⟨y,⟨b,hb,hy⟩,h⟩ := N.exists_reachable_sample hu hz (.of_forall fun _ => by simp [positive])
  obtain ⟨c,hc,he⟩ := exists_common_budget hu N.system.low
  refine ⟨fun a => b a * c a,hb.mul hc,?_⟩
  filter_upwards [h,hy,he] with a h hy he
  obtain ⟨K,fK,hg,hK,hb,_⟩ := hy
  obtain ⟨J,fJ,m,hc,_,_,hj⟩ := he
  letI := fK
  letI := fJ
  let E := K ⊔ J
  letI : NumberField E := NumberField.of_module_finite ℚ E
  have ht : ∀ i e, (N.p a i).coeff e ∈ E := by
    intro i e
    obtain ⟨t,he,_⟩ := (hj i).2 e
    rw [← he]
    exact (le_sup_right : J ≤ E) t.property
  refine ⟨E,inferInstance,hg.trans le_sup_left,(IntermediateField.finrank_sup_le K J).trans (Nat.mul_le_mul hb hc),ht,?_⟩
  obtain ⟨A⟩ := exists_chart N.s h.target_mem.1.2.1
  have ha : A.prime = N.prime a := (N.chart a).prime_eq_at_regular A h.source_mem.1.2.2 h.target_mem.2
  rw [← ha]
  exact A.defined_over_field h.target_mem.1.2.2 E (fun i => (le_sup_left : K ≤ E) (hK i)) (fun i _ => ht i)

end
end ZilberPink.Precision.Locus
