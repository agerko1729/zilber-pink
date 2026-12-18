import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.MvPolynomial
import ZilberPink.Base

/-!
# Classical compactness of a projective base

Every point has a representative on the unit sphere. The intersection
of that sphere with a closed cone is compact. A classical neighborhood
lifts to a neighborhood of each nonzero representative, since chart
ratios vary continuously where the denominator is nonzero. This proof
requires no continuity of the chosen representatives on the base.
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology

variable {n : ℕ}

theorem AlgebraicCone.isClosed {C : Set (Vec n)} (hC : AlgebraicCone C) : IsClosed C := by
  obtain ⟨E, rfl⟩ := hC.1
  simp_rw [setOf_forall]
  exact isClosed_iInter fun f => isClosed_iInter fun _ =>
    isClosed_eq (MvPolynomial.continuous_eval f) continuous_const

namespace ProjectiveModel

variable {X : Type*} [TopologicalSpace X] (M : ProjectiveModel X n)

/-- The affine cone over the image of the base, including its vertex. -/
def repCone : Set (Vec n) := {v | v = 0 ∨ ∃ x, ∃ c : ℂ, c ≠ 0 ∧ v = c • M.rep x}

/-- The embedding has projective image. -/
def Projective : Prop := AlgebraicCone M.repCone

/-- Finite subcovers for classical neighborhoods, independently of
the Zariski topology on the base. -/
def ClassicallyCompact : Prop :=
  ∀ U : X → Set X, (∀ x, M.Near x (· ∈ U x)) → ∃ F : Finset X, ∀ x, ∃ y ∈ F, x ∈ U y

/-- A neighborhood lifts around every nonzero representative. -/
theorem Near.lift_rep {M : ProjectiveModel X n} {x : X} {P : X → Prop} (h : M.Near x P)
    {c : ℂ} (hc : c ≠ 0) :
    ∀ᶠ v in 𝓝 (c • M.rep x), ∀ y (a : ℂ), a ≠ 0 → v = a • M.rep y → P y := by
  obtain ⟨j, hj, U, hU, hP⟩ := h
  let f : Vec n → Vec n := fun v i => v i / v j
  have he (y : X) (a : ℂ) (ha : a ≠ 0) : f (a • M.rep y) = M.chart j y := by
    funext i
    exact mul_div_mul_left _ _ ha
  have h₀ : (c • M.rep x) j ≠ 0 := mul_ne_zero hc hj
  have hf : ContinuousAt f (c • M.rep x) :=
    continuousAt_pi.mpr fun i => (continuous_apply i).continuousAt.div
      (continuous_apply j).continuousAt h₀
  rw [← he x c hc] at hU
  filter_upwards [hf hU, (continuous_apply j).continuousAt.eventually_ne h₀] with v hv hne y a ha heq
  subst v
  exact hP y (right_ne_zero_of_mul hne) ((he y a ha) ▸ hv)

/-- Classical closedness of the cone suffices. -/
theorem classicallyCompact_of_isClosed_repCone (hM : IsClosed M.repCone) : M.ClassicallyCompact := by
  intro U hU
  let S := Metric.sphere (0 : Vec n) 1 ∩ M.repCone
  have hS : IsCompact S := (isCompact_sphere _ _).inter_right hM
  let O (x : X) := interior {v : Vec n | ∀ y (a : ℂ), a ≠ 0 → v = a • M.rep y → y ∈ U x}
  have hcover : S ⊆ ⋃ x, O x := by
    rintro v ⟨hs, rfl | ⟨x, c, hc, rfl⟩⟩
    · simp at hs
    · exact mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr ((hU x).lift_rep hc)⟩
  obtain ⟨F, hF⟩ := hS.elim_finite_subcover O (fun _ => isOpen_interior) hcover
  refine ⟨F, fun x => ?_⟩
  have hx : ‖M.rep x‖ ≠ 0 := norm_ne_zero_iff.mpr (M.nonzero x)
  let c := (‖M.rep x‖ : ℂ)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (by exact_mod_cast hx)
  have hs : c • M.rep x ∈ S := by
    refine ⟨mem_sphere_zero_iff_norm.mpr ?_, Or.inr ⟨x, c, hc, rfl⟩⟩
    simp [norm_smul, c, hx]
  obtain ⟨y, hy, h⟩ := mem_iUnion₂.mp (hF hs)
  exact ⟨y, hy, interior_subset h x c hc rfl⟩

theorem Projective.classicallyCompact {M : ProjectiveModel X n} (hM : M.Projective) :
    M.ClassicallyCompact :=
  M.classicallyCompact_of_isClosed_repCone (AlgebraicCone.isClosed hM)

end ProjectiveModel
end ZilberPink.Coordinates
