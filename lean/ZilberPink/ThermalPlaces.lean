import ZilberPink.ThermalOrientation
import ZilberPink.ThermalCoupling

namespace ZilberPink.Thermal

open Set Function Filter
open scoped Topology
noncomputable section

open NumberField MeasureTheory RiemannCover GaloisPacket

namespace Places
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Only the marginal law of the place is used. Auxiliary local data
can vary arbitrarily across the fibers. -/
structure Sampling (L : SubfieldQ) [NumberField L] (μ : Measure Ω) where
  place : Ω → InfinitePlace L
  meas : ∀ A : Set (InfinitePlace L), MeasurableSet (place ⁻¹' A)
  weight : ∀ v, μ.real (place ⁻¹' {v}) = v.mult / (Module.finrank ℚ L : ℝ)

namespace Sampling
variable {L : SubfieldQ} [NumberField L] (P : Sampling L μ)

def event (A : Set (L →+* ℂ)) := P.place ⁻¹' (InfinitePlace.mk '' A)

variable [IsProbabilityMeasure μ]

theorem event_mass {i : L} {A : Set (L →+* ℂ)} (hA : A ⊆ oriented i) :
    μ.real (P.event A) = 2 * mass A := by
  classical
  let S := InfinitePlace.mk '' A
  have hs := S.toFinite
  have ht := sum_measureReal_preimage_singleton (μ := μ) hs.toFinset (fun y _ => P.meas {y})
  rw [hs.coe_toFinset] at ht
  change μ.real (P.place ⁻¹' S) = _
  rw [← ht]
  calc
    _ = ∑ _ ∈ hs.toFinset, (2:ℝ)/(Module.finrank ℚ L) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      obtain ⟨σ,hσ,rfl⟩ := hs.mem_toFinset.mp hv
      rw [P.weight,mult_two i (hA hσ)]
      norm_num
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,← ncard_eq_toFinset_card S hs,
        show S.ncard = A.ncard from ((injective_on i).mono hA).ncard_image,mass,card_embeddings]
      ring

def packet {K : SubfieldQ} [FiniteDimensional ℚ K] (h : K ≤ L) (g : GalQ)
    {i : K} (hi : embedding K g i = Complex.I) : Packet μ (1/(Module.finrank ℚ K:ℝ)) where
  event := P.event (GaloisPacket.packet h g)
  measurable := P.meas _
  delta_pos := one_div_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos)
  mass := by
    rw [P.event_mass (packet_oriented hi),mass_packet]
    have ht : (0:ℝ) ≤ 1/(Module.finrank ℚ K:ℝ) := by positivity
    linarith

/-- The conditional marginal on embeddings is uniform, including after
any enlargement of the coefficient field. -/
theorem conditional_mass {i : L} {A B : Set (L →+* ℂ)} (hA : A ⊆ oriented i) (hB : B ⊆ A) :
    μ.real (P.event B) / μ.real (P.event A) = B.ncard / (A.ncard:ℝ) := by
  rw [P.event_mass hA,P.event_mass (hB.trans hA)]
  unfold mass
  rw [card_embeddings]
  have hn : (Module.finrank ℚ L:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  by_cases he : A.ncard = 0
  · simp [he]
  have hp : (A.ncard:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he
  field_simp

end Sampling
end Places
end
end ZilberPink.Thermal
