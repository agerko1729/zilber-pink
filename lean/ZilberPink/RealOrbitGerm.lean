import ZilberPink.ExpProduct
import ZilberPink.LocalLattice
import ZilberPink.OrbitGerm
import ZilberPink.PolarizedOrbit
import ZilberPink.RealSlice

/-!
# Holomorphic germs in the orbit of the real group

Split the differential of the product of two exponentials
into a real direction and a complex direction preserving the
flag. The constant rank theorem and a real submersion turn
this linear splitting into a local factorization of group
elements in the exponential image. The real factor is joined
to the identity in the real group.
-/

namespace ZilberPink.Coordinates

open Filter Set Module
open scoped Topology Matrix.Norms.Frobenius

variable {r : ℕ} {G : Set (Mat r)} {w : ℤ} {a : Fin r → ℤ}
    {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}

namespace RationalGroup

variable (hG : RationalGroup G) (hB : Polarized w a Q B) (hT : hodgeTorus w a B ⊆ G)

include hB hT in
/-- Near zero, the complex exponential of a Lie direction is
the product of a real exponential and one preserving the flag. -/
theorem eventually_exp_factor :
    ∀ᶠ v : lieSpace hG in 𝓝 0, ∃ A ∈ realLieSpace hG, ∃ P ∈ parabolicSpace a B,
      P ∈ lieSpace hG ∧ NormedSpace.exp v.val = NormedSpace.exp A * NormedSpace.exp P := by
  let L := lieSpace hG
  let S : Submodule ℝ (L × L) :=
    ((realLieSpace hG).comap (L.subtype.restrictScalars ℝ)).prod
      (((parabolicSpace a B).restrictScalars ℝ).comap (L.subtype.restrictScalars ℝ))
  have hs : ∀ v, ∃ u ∈ S, fderiv ℂ hG.expProduct 0 u = fderiv ℂ hG.expProduct 0 v := by
    intro v
    let T := v.1.val + v.2.val
    have ht : T ∈ L := L.add_mem v.1.property v.2.property
    obtain ⟨A, hA, hP⟩ := exists_realLie_mod_parabolic hG hB hT ht
    let u : L × L := (⟨A, hA.1⟩, ⟨T - A, L.sub_mem ht hA.1⟩)
    refine ⟨u, ⟨hA, hP⟩, ?_⟩
    rw [hG.expProduct_fderiv_zero, hG.expProduct_fderiv_zero]
    exact add_sub_cancel A T
  have he := ConstantRank.exists_real_parameters (hG.expProduct_analyticAt 0) hG.expProduct_rank_le S hs
  have ht : Tendsto (fun v : L => (v, (0 : L))) (𝓝 0) (𝓝 0) :=
    (continuous_id.prodMk continuous_const).tendsto 0
  filter_upwards [ht.eventually he] with v hv
  obtain ⟨u, ⟨hu, hp⟩, heq⟩ := hv
  refine ⟨u.1.val, hu, u.2.val, hp, u.2.property, ?_⟩
  simpa [expProduct] using heq.symm

include hB hT in
theorem eventually_exp_real_orbit :
    ∀ᶠ v : lieSpace hG in 𝓝 0, NormedSpace.exp v.val * B ∈ orbitFrames a (realIdentityGroup G) B := by
  filter_upwards [hG.eventually_exp_factor hB hT] with v hv
  obtain ⟨A, hA, P, hP, _, he⟩ := hv
  have hd : (NormedSpace.exp v.val * B).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (hG.det_ne (hG.exp_mem v.property)) hB.basis
  refine ⟨hd, NormedSpace.exp A, hG.exp_mem_realIdentityGroup hA, fun p => ?_⟩
  rw [he, mul_assoc]
  exact (columnSpace_mul _ _ _).trans
    ((congrArg ((NormedSpace.exp A).mulVec '' ·) (step_exp_mul hP p)).trans
      (columnSpace_mul _ _ _).symm)

include hB hT in
/-- Even in the orbit of the identity path component of the
real group, an immersed holomorphic flag germ attains the
complex orbit rank at the reference flag. -/
theorem exists_immersed_real_orbit_germ :
    ∃ (k : ℕ) (F : Vec k → Mat r), (k : ℤ) = Filtered.rank (parabolicSpace a B) (lieSpace hG) ∧
      F 0 = B ∧ (∀ i j, AnalyticAt ℂ (fun t => F t i j) 0) ∧
      (∀ᶠ t in 𝓝 0, F t ∈ orbitFrames a (realIdentityGroup G) B) ∧
      Function.Injective (flagDerivative a F) := by
  let L := lieSpace hG
  let e := (finBasis ℂ L).equivFun.symm
  let f := LinearMap.toContinuousLinearMap e.toLinearMap
  let D := LinearMap.toContinuousLinearMap (L.subtype.comp e.toLinearMap)
  let Φ := fun t => NormedSpace.exp (D t)
  have h₀ : Φ 0 = 1 := by simp [Φ]
  have ha (i j : Fin r) : AnalyticAt ℂ (fun t => Φ t i j) 0 := by
    let p := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)
    exact (p.analyticAt _).comp ((NormedSpace.exp_analytic _).comp (D.analyticAt 0))
  have he : (tangentMap Φ).range = L := by
    rw [show tangentMap Φ = D.toLinearMap from tangentMap_exp_linear D]
    change (L.subtype.comp e.toLinearMap).range = L
    rw [LinearMap.range_comp, e.range, Submodule.map_top, Submodule.range_subtype]
  let F := fun t => Φ t * B
  have hf : F 0 = B := by simp [F, h₀]
  have hb : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0 :=
    analytic_mul_frame (B := fun _ => B) ha fun _ _ => analyticAt_const
  have ht : Tendsto f (𝓝 0) (𝓝 0) := by simpa only [map_zero] using f.continuous.tendsto 0
  have hm : ∀ᶠ t in 𝓝 0, F t ∈ orbitFrames a (realIdentityGroup G) B :=
    ht.eventually (hG.eventually_exp_real_orbit hB hT)
  obtain ⟨R, hR⟩ := exists_immersed_subgerm a hf hB.basis hb hm
  refine ⟨flagRank a F, R, ?_, hR⟩
  rw [← rank_frameDerivative_eq_flagRank a (hf.symm ▸ hB.basis), hf,
    show frameDerivative F = tangentMap Φ from frameDerivative_mul_const hB.basis h₀ ha, he]

include hB hT in
theorem realOrbitRank_isGreatest :
    IsGreatest (orbitGermRanks a (realIdentityGroup G) B)
      (Filtered.rank (parabolicSpace a B) (lieSpace hG)) := by
  constructor
  · obtain ⟨k, F, he, _, ha, hm, hi⟩ := hG.exists_immersed_real_orbit_germ hB hT
    have hr : flagRank a F = k := by
      simpa only [flagRank, Vec, finrank_pi, Fintype.card_fin] using LinearMap.finrank_range_of_inj hi
    exact ⟨k, F, ha, hm, by rw [hr, he]⟩
  · rintro _ ⟨d, F, ha, hm, rfl⟩
    apply (hG.orbitRank_isGreatest hB hT).2
    refine ⟨d, F, ha, ?_, rfl⟩
    filter_upwards [hm] with t ht
    obtain ⟨hdet, A, hA, he⟩ := ht
    exact ⟨hdet, A, realIdentityGroup_subset hA, he⟩

end RationalGroup

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n : ℕ} {M : ProjectiveModel X n} (V : Variation M r) {Y : Subvariety X} {i x : X}

/-- At any point of maximal group dimension, in any available
marking, the maximal germ rank in the real orbit is the domain
dimension used in the coordinate conjecture. -/
theorem domain_realOrbit_of_max_group (hc : AnalyticCover M (Y : Set X)) (hx : x ∈ (Y : Set X))
    (hi : x ∈ V.patch i) (hm : V.dimPointLie x = V.data.g Y) :
    IsGreatest (orbitGermRanks V.label (realIdentityGroup (V.markedGroup i x)) (V.H i x))
      (V.data.a Y) := by
  rw [← V.orbit_of_max_group (V.rankCover_of_analytic hc) hx hm, V.chart_orbitRank hi]
  exact (V.markedGroup_rational hi).realOrbitRank_isGreatest
    (V.polarized i x hi) (torus_le_pointGroup _ _ _)

/-- At the chosen maximal point the domain rank is attained
by a holomorphic immersion of flags. Each flag in the germ
has a pure splitting obtained by the real action of the
point group and polarized by the original rational form. -/
theorem exists_polarized_orbit_germ (hc : AnalyticCover M (Y : Set X)) (hx : x ∈ (Y : Set X))
    (hi : x ∈ V.patch i) (hm : V.dimPointLie x = V.data.g Y) :
    ∃ (k : ℕ) (F : Vec k → Mat r), (k : ℤ) = V.data.a Y ∧ F 0 = V.H i x ∧
      (∀ u v, AnalyticAt ℂ (fun t => F t u v) 0) ∧ Function.Injective (flagDerivative V.label F) ∧
      ∀ᶠ t in 𝓝 0, (F t).det ≠ 0 ∧ ∃ T ∈ realIdentityGroup (V.markedGroup i x),
        Polarized V.weight V.label (V.Q i) (T * V.H i x) ∧
        ∀ p, step V.label (F t) p = step V.label (T * V.H i x) p := by
  have hB := V.polarized i x hi
  obtain ⟨k, F, he, h₀, ha, hr, hd⟩ :=
    (V.markedGroup_rational hi).exists_immersed_real_orbit_germ hB (torus_le_pointGroup _ _ _)
  have hk : (k : ℤ) = V.data.a Y :=
    (he.trans (V.chart_orbitRank hi).symm).trans (V.orbit_of_max_group (V.rankCover_of_analytic hc) hx hm)
  refine ⟨k, F, hk, h₀, ha, hd, ?_⟩
  filter_upwards [hr] with t ht
  obtain ⟨hdet, T, hT, hF⟩ := ht
  exact ⟨hdet, T, hT, hB.of_realIdentityGroup hT, hF⟩

end Variation
end ZilberPink.Coordinates
