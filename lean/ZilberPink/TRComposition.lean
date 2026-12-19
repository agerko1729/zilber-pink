import ZilberPink.TRRepresentation
import ZilberPink.TRRegularExtension
import ZilberPink.HCComposition
import ZilberPink.MTPullback

/-! # Changing markings, composition and pullback of local representations -/

namespace ZilberPink.Coordinates.Variation

variable {X : Type} [TopologicalSpace X] {n r s t : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {W : Variation M s} {U : Variation M t} {i j l x : X}

theorem near_chartRepresentation_comp {φ : Mat r → Mat s} {ψ : Mat s → Mat t}
    (hp : M.Near x (V.ChartRepresentation W i j φ)) (hq : M.Near x (W.ChartRepresentation U j l ψ)) :
    ∃ F, M.Near x (V.ChartRepresentation U i l F) := by
  obtain ⟨F, hF⟩ := RegularHom.exists_composite hp.self.2.2.1.regular hq.self.2.2.1.regular
  refine ⟨F, (hp.and hq).mono ?_⟩
  rintro y ⟨⟨hi, hj, hf, he⟩, ⟨_, hl, hg, he'⟩⟩
  have hB := (V.polarized i y hi).basis
  have hm := hf.maps_pointGroup hB (W.polarized j y hj).basis he
  obtain ⟨hr, ht⟩ := hF (V.markedGroup_rational hi) hf hg hm
  refine ⟨hi, hl, hr, fun z hz => ?_⟩
  rw [ht (torus_le_pointGroup _ _ _ (torusOperator_mem _ _ _ hB hz)), Function.comp_apply, he z hz, he' z hz]

theorem near_chartRepresentation_transition (hi : x ∈ V.patch i) (hj : x ∈ V.patch j) :
    M.Near x (V.ChartRepresentation V j i (MTQuotient.ofChange (V.transition hi hj)).l) :=
  (near_chartQuotient_transition hi hj).mono fun _ h => h.representation rfl

namespace LocalHodgeRepresentation

theorem preferred (h : V.LocalHodgeRepresentation W) (x : X) : ∃ F, M.Near x (V.ChartRepresentation W x x F) := by
  obtain ⟨i, j, φ, hp⟩ := h x
  obtain ⟨_, hk⟩ := near_chartRepresentation_comp (near_chartRepresentation_transition hp.self.1 (V.covers x)) hp
  exact near_chartRepresentation_comp hk (near_chartRepresentation_transition (W.covers x) hp.self.2.1)

theorem refl (V : Variation M r) : V.LocalHodgeRepresentation V := (LocalHodgeQuotient.refl V).representation

theorem trans (h : V.LocalHodgeRepresentation W) (k : W.LocalHodgeRepresentation U) : V.LocalHodgeRepresentation U := by
  intro x
  obtain ⟨_, hp⟩ := h.preferred x
  obtain ⟨_, hq⟩ := k.preferred x
  exact ⟨x, x, near_chartRepresentation_comp hp hq⟩

theorem pullback {Y : Type} [TopologicalSpace Y] {m : ℕ} {N : ProjectiveModel Y m} {f : Y → X}
    (h : V.LocalHodgeRepresentation W) (hf : N.RegularInCharts M f) :
    (V.pullback hf).LocalHodgeRepresentation (W.pullback hf) := by
  intro y
  obtain ⟨F, hp⟩ := h.preferred (f y)
  exact ⟨y, y, F, hf.preimage_near hp⟩

end LocalHodgeRepresentation
end ZilberPink.Coordinates.Variation
