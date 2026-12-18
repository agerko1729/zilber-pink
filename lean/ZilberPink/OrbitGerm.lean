import ZilberPink.AnalyticCover
import ZilberPink.ClosureFlagBound
import ZilberPink.FlagRankSemicontinuity
import ZilberPink.LieGerm

/-!
# Attaining the flag orbit rank by a holomorphic germ

A group germ through the identity realizes the Lie space.
Applying it to a reference frame realizes the quotient rank
modulo the flag stabilizer. At a polarized reference point
whose Hodge torus is contained in the group, this is the
largest rank among all holomorphic flag germs in the orbit.
-/

namespace ZilberPink.Coordinates

open Filter Module
open scoped Topology

variable {r d : ℕ} {a : Fin r → ℤ} {G : Set (Mat r)} {B : Mat r}

/-- Ranks of holomorphic germs in the orbit of the reference
flag. Membership is tested on flags, with no analytic choice of
group elements required. The center may be anywhere on the orbit. -/
def orbitGermRanks (a : Fin r → ℤ) (G : Set (Mat r)) (B : Mat r) : Set ℤ :=
  {k | ∃ (d : ℕ) (F : Vec d → Mat r), (∀ i j, AnalyticAt ℂ (fun t => F t i j) 0) ∧
    (∀ᶠ t in 𝓝 0, F t ∈ orbitFrames a G B) ∧ (flagRank a F : ℤ) = k}

theorem frameDerivative_mul_const {Φ : Vec d → Mat r} (hB : B.det ≠ 0)
    (h₀ : Φ 0 = 1) (ha : ∀ i j, AnalyticAt ℂ (fun t => Φ t i j) 0) :
    frameDerivative (fun t => Φ t * B) = tangentMap Φ := by
  apply LinearMap.ext
  intro v
  have hz : tangent (fun _ : Vec d => B) v = 0 := by ext i j; simp [tangent]
  change tangent (fun t => Φ t * B) v * (Φ 0 * B)⁻¹ = tangent Φ v
  rw [tangent_mul_frame (B := fun _ => B) ha (fun _ _ => analyticAt_const), hz, mul_zero,
    zero_add, h₀, one_mul, mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB), mul_one]

/-- Restrict the parameter domain to a complement of the flag
derivative kernel while preserving the image condition. -/
theorem exists_immersed_subgerm (a : Fin r → ℤ) {F : Vec d → Mat r} {S : Set (Mat r)}
    (hf : F 0 = B) (hB : B.det ≠ 0) (hb : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0)
    (hm : ∀ᶠ t in 𝓝 0, F t ∈ S) :
    ∃ Q : Vec (flagRank a F) → Mat r, Q 0 = B ∧ (∀ i j, AnalyticAt ℂ (fun t => Q t i j) 0) ∧
      (∀ᶠ t in 𝓝 0, Q t ∈ S) ∧ Function.Injective (flagDerivative a Q) := by
  let D := flagDerivative a F
  obtain ⟨s, hs⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  let e := (finBasis ℂ D.range).equivFun.symm
  let L := LinearMap.toContinuousLinearMap (s.comp e.toLinearMap)
  have ht : Tendsto L (𝓝 0) (𝓝 0) := by simpa only [map_zero] using L.continuous.tendsto 0
  have hz : (F ∘ L) 0 = B := by simp only [Function.comp_apply, map_zero, hf]
  refine ⟨F ∘ L, hz,
    fun i j => (hb i j).comp_of_eq (L.analyticAt 0) L.map_zero, ht.eventually hm, ?_⟩
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  have hh := (flagDerivative_eq_zero_iff (hz.symm ▸ hB) v).mp hv
  have hD : D (L v) = 0 := (flagDerivative_eq_zero_iff (hf.symm ▸ hB) _).mpr
    ((mem_flagKernel_comp_linear L hb v).mp hh)
  have hh' : (D.rangeRestrict.comp s) (e v) = 0 := Subtype.ext hD
  rw [hs, LinearMap.id_apply] at hh'
  exact e.map_eq_zero_iff.mp hh'

namespace RationalGroup

variable (hG : RationalGroup G)

/-- The entire Lie space is realized by an immersive group germ.
Its translated flag has rank equal to the filtered Lie rank. -/
theorem exists_lie_flag_germ (a : Fin r → ℤ) (hB : B.det ≠ 0) :
    ∃ Φ : Vec (finrank ℂ (lieSpace hG)) → Mat r, Φ 0 = 1 ∧ (∀ᶠ t in 𝓝 0, Φ t ∈ G) ∧
      (∀ i j, AnalyticAt ℂ (fun t => Φ t i j) 0) ∧
      (tangentMap Φ).range = lieSpace hG ∧ Function.Injective (tangentMap Φ) ∧
      (flagRank a (fun t => Φ t * B) : ℤ) = Filtered.rank (parabolicSpace a B) (lieSpace hG) := by
  obtain ⟨Φ, h₀, hm, ha, he, hi⟩ := hG.exists_immersed_lie_germ
  refine ⟨Φ, h₀, hm, ha, he, hi, ?_⟩
  let F := fun t => Φ t * B
  have hf : F 0 = B := by simp [F, h₀]
  change (flagRank a F : ℤ) = _
  rw [← rank_frameDerivative_eq_flagRank a (hf.symm ▸ hB), hf,
    show frameDerivative F = tangentMap Φ from frameDerivative_mul_const hB h₀ ha, he]

/-- A slice of the germ through the reference flag has injective
flag derivative in exactly the dimension of the filtered Lie rank. -/
theorem exists_immersed_orbit_germ (a : Fin r → ℤ) (hB : B.det ≠ 0) :
    ∃ (k : ℕ) (F : Vec k → Mat r), (k : ℤ) = Filtered.rank (parabolicSpace a B) (lieSpace hG) ∧
      F 0 = B ∧ (∀ i j, AnalyticAt ℂ (fun t => F t i j) 0) ∧
      (∀ᶠ t in 𝓝 0, F t ∈ orbitFrames a G B) ∧ Function.Injective (flagDerivative a F) := by
  obtain ⟨Φ, h₀, hm, ha, _, _, he⟩ := hG.exists_lie_flag_germ a hB
  let F := fun t => Φ t * B
  have hf : F 0 = B := by simp [F, h₀]
  have hb : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0 :=
    analytic_mul_frame (B := fun _ => B) ha fun _ _ => analyticAt_const
  have hF : ∀ᶠ t in 𝓝 0, F t ∈ orbitFrames a G B := hm.mono fun t ht =>
    ⟨by rw [show F t = Φ t * B from rfl, Matrix.det_mul]; exact mul_ne_zero (hG.det_ne ht) hB,
      Φ t, ht, fun _ => rfl⟩
  obtain ⟨Q, hQ⟩ := exists_immersed_subgerm a hf hB hb hF
  exact ⟨flagRank a F, Q, he, hQ⟩

/-- The orbit rank is the maximum over analytic flag germs in
the orbit, including germs with no specified lift to the group. -/
theorem orbitRank_isGreatest {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    (hB : Polarized w a Q B) (hT : hodgeTorus w a B ⊆ G) :
    IsGreatest (orbitGermRanks a G B) (Filtered.rank (parabolicSpace a B) (lieSpace hG)) := by
  constructor
  · obtain ⟨k, F, he, _, ha, hm, hi⟩ := hG.exists_immersed_orbit_germ a hB.basis
    have hr : flagRank a F = k := by
      simpa only [flagRank, Vec, finrank_pi, Fintype.card_fin] using LinearMap.finrank_range_of_inj hi
    exact ⟨k, F, ha, hm, by rw [hr, he]⟩
  · rintro _ ⟨d, F, ha, hm, rfl⟩
    have h₀ := hm.self_of_nhds.1
    rw [← rank_frameDerivative_eq_flagRank a h₀]
    exact rank_frameDerivative_le_of_orbit hG hB hT ha h₀ (hm.mono fun _ h => h.2)

end RationalGroup

namespace Variation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {i x : X}

theorem pointOrbitRank_isGreatest (hi : x ∈ V.patch i) :
    IsGreatest (orbitGermRanks V.label (V.markedGroup i x) (V.H i x)) (V.pointOrbitRank x) := by
  rw [V.chart_orbitRank hi]
  exact (V.markedGroup_rational hi).orbitRank_isGreatest (V.polarized i x hi) (torus_le_pointGroup _ _ _)

variable [IrreducibleSpace X] {Z : Subvariety X}

/-- The coordinate domain dimension is attained by a holomorphic
flag germ in a single marked point-group orbit. -/
theorem domain_orbit_isGreatest (Z : Subvariety X) :
    IsGreatest {k | ∃ x ∈ (Z : Set X), ∃ i, x ∈ V.patch i ∧
      k ∈ orbitGermRanks V.label (V.markedGroup i x) (V.H i x)} (V.data.a Z) := by
  have h := V.domain_isGreatest Z
  constructor
  · obtain ⟨x, hx, he⟩ := h.1
    exact ⟨x, hx, x, V.covers x, he ▸ (V.pointOrbitRank_isGreatest (V.covers x)).1⟩
  · rintro k ⟨x, hx, i, hi, hk⟩
    exact ((V.pointOrbitRank_isGreatest hi).2 hk).trans (h.2 ⟨x, hx, rfl⟩)

/-- With an analytic cover, any point of maximal Lie dimension
computes the same maximum in any of its markings. -/
theorem domain_orbit_of_max_group (hc : AnalyticCover M (Z : Set X)) (hx : x ∈ (Z : Set X))
    (hi : x ∈ V.patch i) (hg : V.dimPointLie x = V.data.g Z) :
    IsGreatest (orbitGermRanks V.label (V.markedGroup i x) (V.H i x)) (V.data.a Z) := by
  rw [← V.orbit_of_max_group (V.rankCover_of_analytic hc) hx hg]
  exact V.pointOrbitRank_isGreatest hi

end Variation
end ZilberPink.Coordinates
