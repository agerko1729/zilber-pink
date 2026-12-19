import ZilberPink.GOTransport
import ZilberPink.PGCoordinates
import ZilberPink.ConeOperations
import ZilberPink.SmoothMarkedDescent

/-!
# Open submodels in inherited projective coordinates
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter Topology
open scoped Topology

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
    {n d : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T n} {f : T → X}

namespace SameCoordinates

variable (h : N.SameCoordinates M f)
include h

theorem chart_eq (j : Fin n) (x : T) : M.chart j (f x) = N.chart j x := by
  obtain ⟨c, hc, he⟩ := h x
  ext i
  simp only [chart, he, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

theorem chart_ne_iff (x : T) (j : Fin n) : M.rep (f x) j ≠ 0 ↔ N.rep x j ≠ 0 := by
  obtain ⟨c, hc, he⟩ := h x
  rw [he, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff]
  exact ⟨And.right, fun h => ⟨hc, h⟩⟩

theorem isEmbedding_points : IsEmbedding h.regular.onPoints := by
  refine ⟨isInducing_iff_nhds.mpr fun u => ?_, fun x y hxy => ?_⟩
  · refine le_antisymm (map_le_iff_le_comap.mp (h.regular.onPoints.continuous.tendsto u)) ?_
    intro S hS
    obtain ⟨j, hj, W, hw, he⟩ := (N.eventually_point_iff (N.value u) (· ∈ S)).mp hS
    let A := {z : M.Points | M.rep (M.value z) j ≠ 0 ∧ M.chart j (M.value z) ∈ W}
    have ha : A ∈ 𝓝 (h.regular.onPoints u) := by
      apply (M.eventually_point_iff (f (N.value u)) _).mpr
      exact ⟨j, (h.chart_ne_iff _ _).mpr hj, W, by rwa [h.chart_eq], fun _ hi hz => ⟨hi, hz⟩⟩
    refine mem_comap.mpr ⟨A, ha, ?_⟩
    intro x hx
    change M.rep (f (N.value x)) j ≠ 0 ∧ M.chart j (f (N.value x)) ∈ W at hx
    rw [h.chart_eq, h.chart_ne_iff] at hx
    exact he _ hx.1 hx.2
  exact congrArg N.point (h.isEmbedding.injective (congrArg M.value hxy))

theorem smoothOfDim (ho : IsOpen (range f)) (hs : M.SmoothOfDim d) : N.SmoothOfDim d := by
  intro x
  obtain ⟨j, hj, idx, s, ha, he, hr⟩ := hs (f x)
  refine ⟨j, (h.chart_ne_iff _ _).mp hj, idx, s, ?_⟩
  dsimp only
  rw [← h.chart_eq j x]
  refine ⟨ha, ?_, (h.regular.preimage_near hr).mono fun y hy => ?_⟩
  · have heq : s (M.chart j (f x) ∘ idx) = M.chart j (f x) := hr.self.2
    obtain ⟨A, hA, hsub⟩ := (M.near_of_isOpen ho (mem_range_self x)).in_chart hj
    rw [← heq] at hA
    filter_upwards [he, ha.continuousAt hA] with t ht ht'
    obtain ⟨hproj, y, hy, he⟩ := ht
    obtain ⟨u, rfl⟩ := hsub y hy (he.symm ▸ ht')
    exact ⟨hproj, u, (h.chart_ne_iff _ _).mp hy, (h.chart_eq _ _).symm.trans he⟩
  rw [h.chart_ne_iff, h.chart_eq] at hy
  exact hy

end SameCoordinates

variable (M) {U : Set X} (ho : IsOpen U)

/-- A Zariski open with its original coordinates and induced topology. -/
def restrictOpen : ProjectiveModel U n where
  rep := M.rep ∘ Subtype.val
  nonzero x := M.nonzero x.val
  injective x y c hc he := Subtype.ext (M.injective _ _ c hc he)
  locallyClosed := by
    obtain ⟨C, D, hc, hd, hCD⟩ := M.locallyClosed
    obtain ⟨E, he, hE⟩ := (M.closed_iff Uᶜ).mp ho.isClosed_compl
    refine ⟨C, D ∪ E, hc, hd.union he, fun v hv => ?_⟩
    constructor
    · rintro ⟨hvC, hvD⟩
      obtain ⟨x, c, hne, rfl⟩ := (hCD v hv).mp ⟨hvC, fun h => hvD (Or.inl h)⟩
      have hx : x ∈ U := by
        by_contra hn
        have hx : x ∈ Uᶜ := hn
        rw [hE] at hx
        exact hvD (Or.inr (he.2 _ hx _ hne))
      exact ⟨⟨x, hx⟩, c, hne, rfl⟩
    rintro ⟨x, c, hne, hvx⟩
    obtain ⟨h₁, h₂⟩ := (hCD v hv).mpr ⟨x.val, c, hne, hvx⟩
    refine ⟨h₁, fun h => ?_⟩
    have hx : x.val ∈ Uᶜ := by
      rw [hE]
      exact (he.nonzero_smul_iff _ hne).mp (hvx ▸ h.resolve_left h₂)
    exact hx x.property
  closed_iff A := by
    constructor
    · intro ha
      obtain ⟨B, hb, he⟩ := IsInducing.subtypeVal.isClosed_iff.mp ha
      obtain ⟨C, hc, rfl⟩ := (M.closed_iff B).mp hb
      exact ⟨C, hc, he.symm⟩
    rintro ⟨C, hc, rfl⟩
    exact ((M.closed_iff _).mpr ⟨C, hc, rfl⟩).preimage continuous_subtype_val

theorem sameCoordinates_restrictOpen : (M.restrictOpen ho).SameCoordinates M Subtype.val :=
  fun _ => ⟨1, one_ne_zero, (one_smul _ _).symm⟩

theorem smooth_restrictOpen [IrreducibleSpace X] [IrreducibleSpace U] (hs : M.Smooth) :
    (M.restrictOpen ho).Smooth :=
  ((M.sameCoordinates_restrictOpen ho).smoothOfDim (by rwa [Subtype.range_coe]) hs.2).smooth

end ZilberPink.Coordinates.ProjectiveModel
