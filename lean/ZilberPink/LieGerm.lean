import ZilberPink.OrbitRank
import ZilberPink.PeriodRank

/-!
# Realizing the Lie space by one holomorphic germ

Choose an arc for each direction and multiply the arcs using
independent complex parameters. The product rule at the identity
gives the sum of the individual derivatives. Taking a basis
realizes the entire Lie space with injective differential.
-/

namespace ZilberPink.Coordinates.RationalGroup

open Filter Module
open scoped Topology

variable {r d : ℕ} {G : Set (Mat r)} (hG : RationalGroup G)

private theorem exists_coordinate_arc (i : Fin d) {T : Mat r} (hT : T ∈ lie G) :
    ∃ F : Vec d → Mat r, F 0 = 1 ∧ (∀ᶠ t in 𝓝 0, F t ∈ G) ∧
      (∀ j k, AnalyticAt ℂ (fun t => F t j k) 0) ∧ ∀ v, tangent F v = v i • T := by
  obtain ⟨f, h₀, hm, hf⟩ := hT
  let p : Vec d →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have hp : Tendsto p (𝓝 0) (𝓝 0) := by simpa using p.continuous.tendsto 0
  refine ⟨f ∘ p, by simp [h₀], hp.eventually hm,
    fun j k => (hf j k).1.comp_of_eq (p.analyticAt 0) p.map_zero, ?_⟩
  intro v
  ext j k
  have hd : DifferentiableAt ℂ (fun y => f y j k) (p 0) := by
    rw [map_zero]
    exact (hf j k).1.differentiableAt
  change fderiv ℂ ((fun y => f y j k) ∘ p) 0 v = v i • T j k
  rw [fderiv_comp 0 hd p.differentiableAt, map_zero, p.fderiv, ContinuousLinearMap.comp_apply,
    fderiv_eq_smul_deriv, (hf j k).2]
  rfl

include hG in
private theorem exists_product_arcs (T : Fin d → Mat r) (hT : ∀ i, T i ∈ lie G)
    (S : Finset (Fin d)) :
    ∃ F : Vec d → Mat r, F 0 = 1 ∧ (∀ᶠ t in 𝓝 0, F t ∈ G) ∧
      (∀ j k, AnalyticAt ℂ (fun t => F t j k) 0) ∧ ∀ v, tangent F v = ∑ i ∈ S, v i • T i := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1, rfl, Eventually.of_forall fun _ => hG.one_mem, fun _ _ => analyticAt_const, ?_⟩
    intro v
    ext i j
    simp [tangent]
  | @insert i S hi ih =>
    obtain ⟨F, hf₀, hm, hf, hd⟩ := ih
    obtain ⟨A, ha₀, hn, ha, he⟩ := exists_coordinate_arc i (hT i)
    refine ⟨fun t => F t * A t, by simp [hf₀, ha₀],
      (hm.and hn).mono fun _ h => hG.mul_mem _ h.1 _ h.2, analytic_mul_frame hf ha, fun v => ?_⟩
    rw [tangent_mul_frame hf ha, hf₀, ha₀, mul_one, one_mul, hd, he, Finset.sum_insert hi]

/-- Prescribe any linear map into the Lie space as the differential of
a holomorphic germ through the identity, with values locally in the group. -/
theorem exists_germ_tangentMap (D : Vec d →ₗ[ℂ] Mat r) (hD : D.range ≤ lieSpace hG) :
    ∃ F : Vec d → Mat r, F 0 = 1 ∧ (∀ᶠ t in 𝓝 0, F t ∈ G) ∧
      (∀ j k, AnalyticAt ℂ (fun t => F t j k) 0) ∧ tangentMap F = D := by
  let b := Pi.basisFun ℂ (Fin d)
  obtain ⟨F, h₀, hm, ha, ht⟩ := hG.exists_product_arcs (fun i => D (b i))
    (fun i => hD ⟨b i, rfl⟩) Finset.univ
  refine ⟨F, h₀, hm, ha, LinearMap.ext fun v => ?_⟩
  change tangent F v = D v
  rw [ht]
  simpa only [map_sum, map_smul, b, Pi.basisFun_repr] using congrArg D (b.sum_repr v)

/-- A single immersive group germ realizes all arc tangents at the identity. -/
theorem exists_immersed_lie_germ :
    ∃ F : Vec (finrank ℂ (lieSpace hG)) → Mat r, F 0 = 1 ∧ (∀ᶠ t in 𝓝 0, F t ∈ G) ∧
      (∀ j k, AnalyticAt ℂ (fun t => F t j k) 0) ∧
      (tangentMap F).range = lieSpace hG ∧ Function.Injective (tangentMap F) := by
  let L := lieSpace hG
  let e := (finBasis ℂ L).equivFun.symm
  let D := L.subtype.comp e.toLinearMap
  have hr : D.range = L := by
    rw [show D = L.subtype.comp e.toLinearMap from rfl, LinearMap.range_comp, e.range,
      Submodule.map_top, Submodule.range_subtype]
  obtain ⟨F, h₀, hm, ha, he⟩ := hG.exists_germ_tangentMap D hr.le
  exact ⟨F, h₀, hm, ha, he ▸ hr, he ▸ Subtype.val_injective.comp e.injective⟩

end ZilberPink.Coordinates.RationalGroup
