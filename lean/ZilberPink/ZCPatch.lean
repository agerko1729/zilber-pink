import ZilberPink.ZCLocal

/-!
# Patching a local metric on an open end
-/

namespace ZilberPink.Energy.Hermitian.FlatMetric

open Filter Set Matrix
open scoped Topology Matrix.Norms.Elementwise ComplexOrder

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {U W : Set ℂ}
    (M : FlatMetric X ρ) (K : LocalMetric X ρ U) (c : EndCut X U W)

noncomputable def blend (p : Ω) (z : ℂ) : Mat r :=
  (1 - c.f z) • M.localForm p z + c.f z • K.H p z

theorem blend_off {p : Ω} (hp : X.z p ∉ U) :
    M.blend K c p =ᶠ[𝓝 (X.z p)] M.localForm p := by
  filter_upwards [c.zero _ (X.proj p).property hp] with z hz
  simp [blend, hz]

theorem blend_on {p : Ω} (hp : X.z p ∉ W) :
    M.blend K c p =ᶠ[𝓝 (X.z p)] K.H p := by
  filter_upwards [c.one _ (X.proj p).property hp] with z hz
  simp [blend, hz]

theorem pos_blend (p : Ω) : (M.blend K c p (X.z p)).PosDef := by
  by_cases h : X.z p ∈ U
  · obtain ⟨hl, hr⟩ := c.bound (X.z p) (X.proj p).property
    rcases hl.eq_or_lt with he | ht
    · simpa [blend, ← he] using M.local_pos p
    rcases hr.eq_or_lt with he | hu
    · simpa [blend, he] using K.pos p h
    exact ((M.local_pos p).smul (sub_pos.mpr hu)).add ((K.pos p h).smul ht)
  rw [(M.blend_off K c h).eq_of_nhds]
  exact M.local_pos p

noncomputable def patch : FlatMetric X ρ where
  value p := M.blend K c p (X.z p)
  localForm := M.blend K c
  pos := M.pos_blend K c
  smooth p := by
    by_cases h : X.z p ∈ U
    · have hf := c.smooth (X.z p) (X.proj p).property
      exact ((contDiffAt_const.sub hf).smul (M.smooth p)).add (hf.smul (K.smooth p h))
    exact (M.smooth p).congr_of_eventuallyEq (M.blend_off K c h)
  agrees p := by
    have hm : ∀ᶠ q in 𝓝 p, M.localForm q (X.z q) = M.localForm p (X.z q) :=
      (M.agrees p).mono fun q h => (M.local_eq q).trans h
    by_cases h : X.z p ∈ U
    · filter_upwards [hm, K.agrees p h] with q hq hu
      simp only [Function.comp_apply, blend, hq, hu]
    have hz : Continuous X.z := continuous_subtype_val.comp X.cover.continuous
    filter_upwards [hm, hz.continuousAt.eventually (c.zero _ (X.proj p).property h)] with q hq ht
    simp only [Function.comp_apply, blend, ht, zero_smul, hq]
  equivariant a p := by
    have he : X.z (X.deck a p) = X.z p := congrArg Subtype.val (X.preserves a p)
    have hm : M.localForm (X.deck a p) (X.z p) = pull (ρ a) (M.localForm p (X.z p)) :=
      (M.local_equivariant a p).eq_of_nhds
    change M.blend K c (X.deck a p) (X.z (X.deck a p)) = pull (ρ a) (M.blend K c p (X.z p))
    rw [he, blend, blend, map_add, map_smul, map_smul, hm]
    by_cases h : X.z p ∈ U
    · rw [K.deck _ _ h]
    rw [show c.f (X.z p) = 0 from (c.zero _ (X.proj p).property h).self_of_nhds, zero_smul, zero_smul]

theorem patch_density_off {p : Ω} (hp : X.z p ∉ U) :
    (M.patch K c).baseDensity (X.z p) = M.baseDensity (X.z p) := by
  rw [baseDensity_eq, baseDensity_eq]
  exact density_congr (M.blend_off K c hp)

theorem patch_density_on {p : Ω} (hp : X.z p ∉ W) :
    (M.patch K c).baseDensity (X.z p) = density (K.H p) (X.z p) := by
  rw [baseDensity_eq]
  exact density_congr (M.blend_on K c hp)

end ZilberPink.Energy.Hermitian.FlatMetric
