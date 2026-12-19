import ZilberPink.NFPencil
import ZilberPink.NGFixedPart
import ZilberPink.FATorus

/-!
# The fixed part on a smooth quasi-projective base

For any vector with finite monodromy orbit, each Hodge
component commutes with path transport. This is a coordinate
version of the fixed part theorem (Schmid, Theorem 7.22).
There is no compactness or boundary hypothesis.
-/

namespace ZilberPink.Coordinates.Variation

open Set Matrix FixedPart

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {x z : X} {v : Vec r} (hs : M.Smooth) (hv : V.FiniteMonodromyOrbit z v)

include hs hv

theorem transportedComponent_of_finiteOrbit_smooth (γ : Path (M.point x) (M.point z)) (p : ℤ) :
    hodgeComponent V.label (V.transportedFrame γ).val v p = hodgeComponent V.label (V.H z z) v p := by
  obtain ⟨D, hD⟩ := exists_goodPencil V.weight V.label
  exact V.transportedComponent_of_pencil hs hD hv γ p

theorem transport_hodgeComponent_smooth (γ : Path (M.point z) (M.point x)) (p : ℤ) :
    (V.transportChange γ).l.mulVec (hodgeComponent V.label (V.H z z) v p) =
      hodgeComponent V.label (V.H x x) ((V.transportChange γ).l.mulVec v) p := by
  obtain ⟨D, hD⟩ := exists_goodPencil V.weight V.label
  exact V.transport_hodgeComponent_of_pencil hs hD hv γ p

theorem monodromy_hodgeComponent_smooth {e : RationalChange r} (he : e ∈ V.monodromyGroup z) (p : ℤ) :
    e.l.mulVec (hodgeComponent V.label (V.H z z) v p) = hodgeComponent V.label (V.H z z) (e.l.mulVec v) p := by
  obtain ⟨γ, rfl⟩ := he
  exact V.transport_hodgeComponent_smooth hs hv γ p

theorem finiteOrbit_hodgeComponent_smooth (p : ℤ) :
    V.FiniteMonodromyOrbit z (hodgeComponent V.label (V.H z z) v p) := by
  apply (hv.image (fun b => hodgeComponent V.label (V.H z z) b p)).subset
  rintro _ ⟨e, he, rfl⟩
  exact ⟨e.l.mulVec v, ⟨e, he, rfl⟩, (V.monodromy_hodgeComponent_smooth hs hv he p).symm⟩

theorem near_constant_hodgeComponent_smooth (p : ℤ) :
    M.Near z fun y => hodgeComponent V.label (V.H z y) v p = hodgeComponent V.label (V.H z z) v p := by
  apply (V.open_connectedPatch hs z z (V.mem_connectedPatch z)).mono
  intro y hy
  obtain ⟨γ, he⟩ := V.realizes_transported_pieces hy (Path.refl (M.point z))
  have h : ∀ q, piece V.label (V.transportedFrame γ).val q = piece V.label (V.H z y) q := by
    simpa using he
  rw [← V.transportedComponent_of_finiteOrbit_smooth hs hv γ p, component_eq, component_eq]
  have hh := proj_eq (V.polarized_transportedFrame γ).basis
    (V.polarized z y (V.connectedPatch_subset z hy)).basis h
  rw [hh, hh]

theorem transportedTorus_of_finiteOrbit_smooth (γ : Path (M.point x) (M.point z)) (t : ℂ) :
    (torusOperator V.weight V.label (V.transportedFrame γ).val t).mulVec v =
      (torusOperator V.weight V.label (V.H z z) t).mulVec v := by
  rw [torus_components _ _ (V.polarized_transportedFrame γ).basis,
    torus_components _ _ (V.polarized z z (V.covers z)).basis]
  simp only [V.transportedComponent_of_finiteOrbit_smooth hs hv γ]

theorem transport_torusOperator_smooth (γ : Path (M.point z) (M.point x)) (t : ℂ) :
    (V.transportChange γ).l.mulVec ((torusOperator V.weight V.label (V.H z z) t).mulVec v) =
      (torusOperator V.weight V.label (V.H x x) t).mulVec ((V.transportChange γ).l.mulVec v) := by
  rw [torus_components _ _ (V.polarized z z (V.covers z)).basis,
    torus_components _ _ (V.polarized x x (V.covers x)).basis, mulVec_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [mulVec_smul, V.transport_hodgeComponent_smooth hs hv γ p]

theorem monodromy_torusOperator_smooth {e : RationalChange r} (he : e ∈ V.monodromyGroup z) (t : ℂ) :
    e.l.mulVec ((torusOperator V.weight V.label (V.H z z) t).mulVec v) =
      (torusOperator V.weight V.label (V.H z z) t).mulVec (e.l.mulVec v) := by
  obtain ⟨γ, rfl⟩ := he
  exact V.transport_torusOperator_smooth hs hv γ t

theorem finiteOrbit_torusOperator_smooth (t : ℂ) :
    V.FiniteMonodromyOrbit z ((torusOperator V.weight V.label (V.H z z) t).mulVec v) := by
  apply (hv.image (torusOperator V.weight V.label (V.H z z) t).mulVec).subset
  rintro _ ⟨e, he, rfl⟩
  exact ⟨e.l.mulVec v, ⟨e, he, rfl⟩, (V.monodromy_torusOperator_smooth hs hv he t).symm⟩

end ZilberPink.Coordinates.Variation
