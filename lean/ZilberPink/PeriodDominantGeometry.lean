import ZilberPink.PeriodDominantFree
import ZilberPink.PeriodCompanionGroup

/-!
# A single dominant regular map suffices for both geometric tests
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

theorem FreeDominant.transported (hv : V.FreeDominant) (hs : M.Smooth) (hp : ProperSingularGeometry) :
    V.ClosedTransported := by
  obtain ⟨B,f,hf,t,hd,hc,ht⟩ := hv
  let G := V.monodromyGroup (f t)
  have hQ : G ≤ PeriodSymmetry.isometries (V.Q (f t)) := by
    rintro _ ⟨γ,rfl⟩
    exact V.transportChange_isometry γ
  have hI : ∀ e ∈ G, e.integral := by
    rintro _ ⟨γ,rfl⟩
    exact V.transportChange_integral γ
  have hl := V.monodromy_domainLevel hs (f t)
  have h := V.pullback_monodromyGroup_le hf t
  have h' := (V.pullback_domainLevel_iff hf hs B.smooth hd t G).mpr hl
  have hB := ((V.pullback hf).geometry_and_companion_of_free B.smooth hp h h' hc ht).2
  exact HasPeriodCompanion.transported le_rfl (V.hasPeriodCompanion_of_pullback hf hs B.smooth hd le_rfl h hB)
    hs hl hQ hI

theorem FreeDominant.geometry_of_proper (hv : V.FreeDominant) (hs : M.Smooth) (hp : ProperSingularGeometry)
    (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ) : V.DomainGeometry hΓ :=
  ⟨hv.transported hs hp,hv.closed_singular hs hp hΓ hl⟩

omit [IrreducibleSpace X] in
theorem FreeCrossingPullback.dominant (h : V.FreeCrossingPullback) : V.FreeDominant := by
  obtain ⟨B,f,hf,hd,hc,h⟩ := h
  let t : B.X := Classical.arbitrary _
  exact ⟨B,f,hf,t,hd.denseRange,hc,h t⟩

end
end ZilberPink.Coordinates.Variation
