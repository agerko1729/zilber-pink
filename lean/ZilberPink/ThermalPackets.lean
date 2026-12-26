import ZilberPink.ThermalExperiment
import ZilberPink.ThermalPlaces
import ZilberPink.GaloisPacketPair

namespace ZilberPink.Thermal

open Set Function Filter
open scoped Topology
noncomputable section

open MeasureTheory NumberField RiemannCover GaloisPacket Module

namespace Places
variable {L K : SubfieldQ} [NumberField L]

theorem extends_embedding (σ : L →+* ℂ) : ∃ τ : ℂ ≃+* ℂ, ∀ a : L, τ a.val.val = σ a := by
  obtain ⟨g,rfl⟩ := embedding_surjective L σ
  obtain ⟨τ,hτ⟩ := extend_to_complex g.toRingEquiv
  exact ⟨τ,fun a => hτ a.val⟩

namespace Sampling
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} (P : Sampling L μ)
    [IsProbabilityMeasure μ] [FiniteDimensional ℚ K] (h : K ≤ L)
    (g : GalQ) {i : K} (h₀ : embedding K 1 i = Complex.I) (h₁ : embedding K g i = Complex.I)
    (t : Scale) (ht : t.delta ≤ 1 / (finrank ℚ K : ℝ))

/-- Two events in a single archimedean experiment. The base field of the
events may be smaller than the coefficient field. -/
def experiment : Experiment t where
  Ω := X
  measurableSpace := inferInstance
  μ := μ
  prob := inferInstance
  A := ⟨_,(P.packet h 1 h₀).measurable,t.delta_pos,ht.trans (P.packet h 1 h₀).mass⟩
  B := ⟨_,(P.packet h g h₁).measurable,t.delta_pos,ht.trans (P.packet h g h₁).mass⟩

theorem representatives_of_experiment :
    ∃ f : InfinitePlace L → (L →+* ℂ), ∃ τ : InfinitePlace L → (ℂ ≃+* ℂ),
    (∀ v, InfinitePlace.mk (f v) = v ∧ ∀ a : L, τ v a.val.val = f v a) ∧
    ∀ s : (P.experiment h g h₀ h₁ t ht).Sample,
      f (P.place s.1.val) ∈ GaloisPacket.packet h 1 ∧ f (P.place s.2.val) ∈ GaloisPacket.packet h g := by
  have he : i^2 = -1 := by
    apply (embedding K 1).injective
    rw [map_pow,h₀,map_neg,map_one,Complex.I_sq]
  have hi : (IntermediateField.inclusion h i)^2 = -1 := by rw [← map_pow,he,map_neg,map_one]
  obtain ⟨f,hf,hf'⟩ := representatives _ hi
  choose τ hτ using fun v => extends_embedding (f v)
  refine ⟨f,τ,fun v => ⟨(hf v).1,hτ v⟩,fun s => ?_⟩
  have hm (a : GalQ) (ha : embedding K a i = Complex.I) (z : X)
      (hz : z ∈ P.event (GaloisPacket.packet h a)) : f (P.place z) ∈ GaloisPacket.packet h a := by
    obtain ⟨σ,hσ,hv⟩ := hz
    rw [← hv,hf' _ (packet_oriented ha hσ)]
    exact hσ
  exact ⟨hm 1 h₀ _ s.1.property,hm g h₁ _ s.2.property⟩

end Sampling

/-- The two packet representatives agree on the distinguished copy of i
if the arithmetic translate fixes a field containing it. -/
theorem orientation_of_fixing {E : SubfieldQ} (h : E ≤ K) (g : E.fixingSubgroup)
    (i : E) (hi : i.val.val = Complex.I) :
    embedding K 1 (IntermediateField.inclusion h i) = Complex.I ∧
    embedding K g.val (IntermediateField.inclusion h i) = Complex.I :=
  ⟨hi,(congrArg Subtype.val (((E.mem_fixingSubgroup_iff g.val).mp g.property) i.val i.property)).trans hi⟩

end Places
end
end ZilberPink.Thermal
