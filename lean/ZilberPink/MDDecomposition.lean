import Mathlib.Topology.Separation.Connected
import ZilberPink.MDComplement
import ZilberPink.MHConjugation
import ZilberPink.MTConnected
import ZilberPink.EADerived
import ZilberPink.AREndHodge
import ZilberPink.ENPolarization

/-!
# A central complement to the derived Lie algebra

Use an invariant complement on the polarized endomorphism
space. For an element of the Lie algebra in this complement,
each bracket lies both in the complement and in the derived
algebra. Connectedness upgrades Lie centrality to group centrality.
-/

namespace ZilberPink.Coordinates

open Set EndHodge

variable {r : ℕ} {G : Set (Mat r)} {w : ℤ} {a : Fin r → ℤ}
    {Q : Matrix (Fin r) (Fin r) ℚ} {B X : Mat r}

theorem RationalGroup.commute_of_lie (hG : RationalGroup G) (hc : IsPreconnected G)
    (h : ∀ T ∈ lie G, Commute T X) {T : Mat r} (ht : T ∈ G) : Commute T X := by
  let f := fun A : Mat r => A * X * A⁻¹
  have hf : ContinuousOn f G := by
    intro A ha
    have hi : ContinuousAt (fun U : Mat r => U⁻¹) A := by
      apply continuousAt_matrix_inv
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (hG.det_ne ha)
    exact ((continuousAt_id.mul continuousAt_const).mul hi).continuousWithinAt
  have hh : (f '' G).Subsingleton := by
    by_contra hn
    exact (hc.image f hf).infinite_of_nontrivial (not_subsingleton_iff.mp hn) (hG.finite_conjugate_orbit h)
  have he : T * X * T⁻¹ = X := by
    simpa only [f, one_mul, inv_one, mul_one] using hh (mem_image_of_mem _ ht) (mem_image_of_mem _ hG.one_mem)
  change T * X = X * T
  rw [← mul_one (T * X), ← T.nonsing_inv_mul (isUnit_iff_ne_zero.mpr (hG.det_ne ht)), ← mul_assoc, he]

theorem pointGroup_derived_decomposition (hB : Polarized w a Q B) (hx : X ∈ lie (pointGroup w a B)) :
    ∃ D ∈ derivedSpan (pointGroup w a B), ∀ T ∈ pointGroup w a B, Commute T (X - D) := by
  let G := pointGroup w a B
  have hg := rational_pointGroup w a B hB.basis
  let H := pointGroup 0 (label a) (action B)
  have hb := EndHodge.polarized hB
  have hh := rational_pointGroup 0 (label a) (action B) hb.basis
  let U := subspace (derivedSpan G)
  have hi : action '' G = H := image_pointGroup w a hB.basis
  have hu : ∀ T ∈ H, MapsTo T.mulVec U U := by
    rw [← hi]
    rintro _ ⟨T, ht, rfl⟩ v hv
    change unpack ((pair T T⁻¹).mulVec v) ∈ derivedSpan G
    rw [unpack_mulVec]
    have hd := isUnit_iff_ne_zero.mpr (hg.det_ne ht)
    have he : sandwich T T⁻¹ 1 = 1 := by
      change T * 1 * T⁻¹ = 1
      rw [mul_one, T.mul_nonsing_inv hd]
    exact maps_derivedSpan_of_maps_lie (T.nonsing_inv_mul hd) (hg.sandwich_lie ht (hg.inv_mem ht) he) hv
  obtain ⟨W, hd, he, hw⟩ := hh.exists_invariant_complement hb (torus_le_pointGroup _ _ _)
    (pointGroup_le_similitudeGroup hb) U hu
  let R := W.comap (unpackEquiv r).symm.toLinearMap
  have hr : G ⊆ normalizer R := by
    intro T ht
    refine ⟨hg.det_ne ht, fun Y hy => ?_⟩
    have hm := hw _ (hi.le (mem_image_of_mem _ ht)) hy
    change (action T).mulVec (pack Y) ∈ W at hm
    change pack (T * Y * T⁻¹) ∈ W
    rwa [← pack_unpack ((action T).mulVec (pack Y)), action, unpack_mulVec, unpack_pack] at hm
  have hm : pack X ∈ U ⊔ W := by rw [he]; exact Submodule.mem_top
  obtain ⟨u, hu, v, hv, he⟩ := Submodule.mem_sup.mp hm
  have hu' : unpack u ∈ derivedSpan G := hu
  have hsub : X - unpack u = unpack v := by
    apply sub_eq_iff_eq_add'.mpr
    exact (unpack_pack X).symm.trans (congrArg unpack he.symm)
  have hv' : unpack v ∈ lie G := by
    rw [← hsub]
    exact (lieSpace hg).sub_mem hx (hg.derivedSpan_le hu')
  have hv'' : unpack v ∈ R := by
    change pack (unpack v) ∈ W
    rwa [pack_unpack]
  refine ⟨unpack u, hu', fun T ht => ?_⟩
  rw [hsub]
  refine hg.commute_of_lie (isConnected_pointGroup w a hB.basis).isPreconnected ?_ ht
  intro S hs
  have hs' : S ∈ lie (normalizer R) := by
    obtain ⟨f, h₀, hf, h'⟩ := hs
    exact ⟨f, h₀, hf.mono (fun _ h => hr h), h'⟩
  let A := S * unpack v - unpack v * S
  have h₁ : pack A ∈ U := by
    change unpack (pack A) ∈ derivedSpan G
    rw [unpack_pack]
    exact bracket_mem_derivedSpan hs hv'
  have h₂ : pack A ∈ W := commutator_mem_of_lie_normalizer hs' hv''
  have hz := Submodule.disjoint_def.mp hd _ h₁ h₂
  exact sub_eq_zero.mp ((unpackEquiv r).symm.injective (hz.trans (map_zero (unpackEquiv r).symm).symm))

end ZilberPink.Coordinates
