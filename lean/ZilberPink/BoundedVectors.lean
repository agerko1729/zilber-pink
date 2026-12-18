import ZilberPink.IntegralFlags
import ZilberPink.SheetDescent

/-!
# Bounded Hodge classes as vectors of a filtration

For a polarized structure of weight zero, a real vector
belongs to the middle Hodge piece exactly when it belongs
to the zeroth filtration step. Near a polarizable filtration
all bounded vectors occur among those at the center.
-/

namespace ZilberPink.Coordinates

open Set Filter
open scoped Topology ComplexOrder

variable {r : ℕ} {a : Fin r → ℤ} {Q P : Matrix (Fin r) (Fin r) ℚ}
  {B D : Mat r} {e : RationalChange r}

/-- The bounded integral vectors in filtration step zero.
Used on polarizable filtrations of weight zero. -/
def boundedVectors (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (B : Mat r) (K : ℕ) : Set (Vec r) :=
  {v | Tensor.IntegralVec v ∧ v ∈ step a B 0 ∧ (pairing Q v v).re ≤ K}

theorem boundedVectors_eq_of_step_eq (h : step a B 0 = step a D 0) (K : ℕ) :
    boundedVectors a Q B K = boundedVectors a Q D K := by simp only [boundedVectors, h]

theorem boundedVectors_image (he : e ∈ integralFlagTransports a Q P B D) (K : ℕ) :
    e.l.mulVec '' boundedVectors a Q B K = boundedVectors a P D K := by
  obtain ⟨hi, hp, hs⟩ := he
  ext v
  constructor
  · rintro ⟨u, ⟨hu, hu', hb⟩, rfl⟩
    refine ⟨hu.mulVec hi.1, ?_, ?_⟩
    · rw [← hs]; exact ⟨u, hu', rfl⟩
    · rwa [hp]
  · rintro ⟨hv, hv', hb⟩
    have hh : e.l.mulVec (e.v.mulVec v) = v := by rw [Matrix.mulVec_mulVec, e.lv, Matrix.one_mulVec]
    refine ⟨e.v.mulVec v, ⟨hv.mulVec hi.2, ?_, ?_⟩, hh⟩
    · rw [← e.reverse_image (hs 0)]; exact ⟨v, hv', rfl⟩
    · rwa [← hp, hh]

theorem boundedVectors_ncard (he : e ∈ integralFlagTransports a Q P B D) (K : ℕ) :
    (boundedVectors a Q B K).ncard = (boundedVectors a P D K).ncard := by
  have hi : Function.Injective e.l.mulVec := by
    intro v u h
    simpa only [Matrix.mulVec_mulVec, e.vl, Matrix.one_mulVec] using congrArg e.v.mulVec h
  rw [← boundedVectors_image he, ncard_image_of_injective _ hi]

private theorem finite_boundedVectors_near (hB : B ∈ polarizedFrames 0 a Q) (K : ℕ) :
    ∃ T : Finset (Vec r), ∀ᶠ D in 𝓝 B, D ∈ polarizedFrames 0 a Q →
      boundedVectors a Q D K ⊆ T := by
  obtain ⟨A, ha, hp, hA⟩ := exists_continuous_weilForm hB
  obtain ⟨T, _, hT⟩ := MetricCompact.finite_integral_near (A := A) (S := univ)
    (fun i j => (continuousAt_pi.mp (continuousAt_pi.mp ha i) j).continuousWithinAt) hp K
  rw [nhdsWithin_univ] at hT
  refine ⟨T, ?_⟩
  filter_upwards [hA, hT] with D hD ht hpol v hv
  obtain ⟨_, H, hH, he⟩ := hpol
  obtain ⟨hi, hs, hb⟩ := hv
  rw [he 0] at hs
  have hh := weil_piece hH ((hH.piece_zero_iff_step hi.real).mpr hs)
  simp only [mul_zero, sub_zero, zpow_zero, one_smul] at hh
  apply ht v hi
  change (dotProduct (star v) ((A D).mulVec v)).re ≤ K
  rw [hD H hH he, weilForm, ← Matrix.mulVec_mulVec, hh, hi.real,
    Matrix.dotProduct_transpose_mulVec, ← pairing_eq_dotProduct]
  exact hb

theorem finite_boundedVectors (hB : B ∈ polarizedFrames 0 a Q) (K : ℕ) :
    (boundedVectors a Q B K).Finite := by
  obtain ⟨T, ht⟩ := finite_boundedVectors_near hB K
  exact T.finite_toSet.subset (ht.self_of_nhds hB)

private theorem eventually_step_mem_imp (hB : B.det ≠ 0) (v : Vec r) :
    ∀ᶠ D in 𝓝 B, D.det ≠ 0 → v ∈ step a D 0 → v ∈ step a B 0 := by
  by_cases h : v ∈ step a B 0
  · exact Eventually.of_forall fun _ _ _ => h
  rw [mem_step_iff a B (isUnit_iff_ne_zero.mpr hB)] at h
  push Not at h
  obtain ⟨i, hi, he⟩ := h
  have hc : ContinuousAt Inv.inv B := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hB
  have ha : Continuous (fun D : Mat r => D.mulVec v i) :=
    (continuous_apply i).comp (continuous_id.matrix_mulVec continuous_const)
  filter_upwards [(ha.continuousAt.comp hc).eventually_ne he] with D hD hd hv
  exact (hD ((mem_step_iff a D (isUnit_iff_ne_zero.mpr hd) _ _).mp hv i hi.not_ge)).elim

theorem eventually_boundedVectors_subset (hB : B ∈ polarizedFrames 0 a Q) (K : ℕ) :
    ∀ᶠ D in 𝓝 B, D ∈ polarizedFrames 0 a Q → boundedVectors a Q D K ⊆ boundedVectors a Q B K := by
  obtain ⟨T, hT⟩ := finite_boundedVectors_near hB K
  filter_upwards [hT, (eventually_all_finset T).mpr (fun v _ => eventually_step_mem_imp (a := a) hB.1 v)]
    with D ht he hD v hv
  exact ⟨hv.1, he v (ht hD hv) hD.1 hv.2.1, hv.2.2⟩

end ZilberPink.Coordinates
