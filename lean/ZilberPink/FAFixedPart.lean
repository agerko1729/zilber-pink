import ZilberPink.FAMaximum
import ZilberPink.FAAlong

/-!
# The fixed part on a compact base

For one complex vector with finite monodromy orbit, every
transported Hodge splitting gives exactly the same components
in the reference lattice. Parallel transport of this vector
commutes with taking components. Each component has finite
orbit, and any loop fixing the vector fixes each component.
-/

namespace ZilberPink.Coordinates.Variation

open Set SplitAnalytic FixedPart

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) {x z : X} {v : Vec r}
    (hs : M.Smooth) (hk : M.ClassicallyCompact) (hv : V.FiniteMonodromyOrbit z v)

theorem finiteOrbit_transport (hv : V.FiniteMonodromyOrbit z v) (γ : Path (M.point z) (M.point x)) :
    V.FiniteMonodromyOrbit x ((V.transportChange γ).l.mulVec v) := by
  apply (V.finite_transported_vectors hv x).subset
  rintro _ ⟨_, ⟨η, rfl⟩, rfl⟩
  refine ⟨(γ.trans η).symm, ?_⟩
  change (V.transportChange (γ.trans η).symm).v.mulVec v =
    (V.transportChange η).l.mulVec ((V.transportChange γ).l.mulVec v)
  rw [V.transportChange_symm, V.transportChange_trans_mul, Matrix.mulVec_mulVec]
  rfl

include hs hk hv

theorem transportedProjection_of_finiteOrbit (γ : Path (M.point x) (M.point z)) (p : ℤ) :
    V.transportedProjection γ v p = (projector V.label (V.H z z) p).mulVec v := by
  obtain ⟨y, η, hmax⟩ := V.exists_max_projection hs hk hv p
  have h := (V.maximizing_projection_iff hs hmax η).mp rfl
  exact ((V.maximizing_projection_iff hs hmax γ).mpr h).trans h.symm

theorem transportedComponent_of_finiteOrbit (γ : Path (M.point x) (M.point z)) (p : ℤ) :
    hodgeComponent V.label (V.transportedFrame γ).val v p = hodgeComponent V.label (V.H z z) v p := by
  rw [component_eq, component_eq]
  exact congrArg₂ (· - ·) (V.transportedProjection_of_finiteOrbit hs hk hv γ p)
    (V.transportedProjection_of_finiteOrbit hs hk hv γ (p + 1))

theorem transport_hodgeComponent (γ : Path (M.point z) (M.point x)) (p : ℤ) :
    (V.transportChange γ).l.mulVec (hodgeComponent V.label (V.H z z) v p) =
      hodgeComponent V.label (V.H x x) ((V.transportChange γ).l.mulVec v) p := by
  rw [← V.transportedComponent_of_finiteOrbit hs hk hv γ.symm p]
  change (V.transportChange γ).l.mulVec (hodgeComponent V.label ((V.transportChange γ.symm).l * V.H x x) v p) = _
  rw [component_transport, V.transportChange_symm, RationalChange.inv_l,
    Matrix.mulVec_mulVec, (V.transportChange γ).lv, Matrix.one_mulVec]
  rfl

theorem monodromy_hodgeComponent {e : RationalChange r} (he : e ∈ V.monodromyGroup z) (p : ℤ) :
    e.l.mulVec (hodgeComponent V.label (V.H z z) v p) = hodgeComponent V.label (V.H z z) (e.l.mulVec v) p := by
  obtain ⟨γ, rfl⟩ := he
  exact V.transport_hodgeComponent hs hk hv γ p

theorem finiteOrbit_hodgeComponent (p : ℤ) :
    V.FiniteMonodromyOrbit z (hodgeComponent V.label (V.H z z) v p) := by
  apply (hv.image (fun b => hodgeComponent V.label (V.H z z) b p)).subset
  rintro _ ⟨e, he, rfl⟩
  exact ⟨e.l.mulVec v, ⟨e, he, rfl⟩, (V.monodromy_hodgeComponent hs hk hv he p).symm⟩

theorem near_constant_hodgeComponent (p : ℤ) :
    M.Near z fun y => hodgeComponent V.label (V.H z y) v p = hodgeComponent V.label (V.H z z) v p := by
  apply (V.open_connectedPatch hs z z (V.mem_connectedPatch z)).mono
  intro y hy
  obtain ⟨γ, he⟩ := V.realizes_transported_pieces hy (Path.refl (M.point z))
  have h : ∀ q, piece V.label (V.transportedFrame γ).val q = piece V.label (V.H z y) q := by
    simpa using he
  rw [← V.transportedComponent_of_finiteOrbit hs hk hv γ p, component_eq, component_eq]
  have hh := proj_eq (V.polarized_transportedFrame γ).basis
    (V.polarized z y (V.connectedPatch_subset z hy)).basis h
  rw [hh, hh]

end ZilberPink.Coordinates.Variation
