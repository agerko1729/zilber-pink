import ZilberPink.FAFixedPart

/-!
# The Hodge torus on vectors of finite monodromy orbit

Parallel transport intertwines the torus operators on these
vectors, even when it does not preserve the whole splitting.
-/

namespace ZilberPink.Coordinates.FixedPart

open Matrix SplitAnalytic

variable {r : ℕ} {B : Mat r}

theorem torus_components (w : ℤ) (a : Fin r → ℤ) (hB : B.det ≠ 0) (t : ℂ) (v : Vec r) :
    (torusOperator w a B t).mulVec v =
      ∑ p ∈ Finset.univ.image a, (t ^ p * (star t) ^ (w - p)) • hodgeComponent a B v p := by
  conv_lhs => rw [← sum_hodgeComponent a hB v, mulVec_sum]
  apply Finset.sum_congr rfl
  intro p _
  let s := fun p => t ^ p * (star t) ^ (w - p)
  exact (column_action_iff a B (op a B s) s).mp (op_columns a B hB s) p _ (hodgeComponent_mem ..)

end ZilberPink.Coordinates.FixedPart

namespace ZilberPink.Coordinates.Variation

open Set Matrix FixedPart

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {x z : X} {v : Vec r}

theorem finiteOrbit_of_fixed (hv : ∀ e ∈ V.monodromyGroup z, e.l.mulVec v = v) :
    V.FiniteMonodromyOrbit z v := by
  apply (finite_singleton v).subset
  rintro _ ⟨e, he, rfl⟩
  exact hv e he

variable [IrreducibleSpace X] (hs : M.Smooth) (hk : M.ClassicallyCompact) (hv : V.FiniteMonodromyOrbit z v)

include hs hk hv

theorem transportedTorus_of_finiteOrbit (γ : Path (M.point x) (M.point z)) (t : ℂ) :
    (torusOperator V.weight V.label (V.transportedFrame γ).val t).mulVec v =
      (torusOperator V.weight V.label (V.H z z) t).mulVec v := by
  rw [torus_components _ _ (V.polarized_transportedFrame γ).basis,
    torus_components _ _ (V.polarized z z (V.covers z)).basis]
  simp only [V.transportedComponent_of_finiteOrbit hs hk hv γ]

theorem transport_torusOperator (γ : Path (M.point z) (M.point x)) (t : ℂ) :
    (V.transportChange γ).l.mulVec ((torusOperator V.weight V.label (V.H z z) t).mulVec v) =
      (torusOperator V.weight V.label (V.H x x) t).mulVec ((V.transportChange γ).l.mulVec v) := by
  rw [torus_components _ _ (V.polarized z z (V.covers z)).basis,
    torus_components _ _ (V.polarized x x (V.covers x)).basis, mulVec_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [mulVec_smul, V.transport_hodgeComponent hs hk hv γ p]

theorem monodromy_torusOperator {e : RationalChange r} (he : e ∈ V.monodromyGroup z) (t : ℂ) :
    e.l.mulVec ((torusOperator V.weight V.label (V.H z z) t).mulVec v) =
      (torusOperator V.weight V.label (V.H z z) t).mulVec (e.l.mulVec v) := by
  obtain ⟨γ, rfl⟩ := he
  exact V.transport_torusOperator hs hk hv γ t

theorem finiteOrbit_torusOperator (t : ℂ) :
    V.FiniteMonodromyOrbit z ((torusOperator V.weight V.label (V.H z z) t).mulVec v) := by
  apply (hv.image (torusOperator V.weight V.label (V.H z z) t).mulVec).subset
  rintro _ ⟨e, he, rfl⟩
  exact ⟨e.l.mulVec v, ⟨e, he, rfl⟩, (V.monodromy_torusOperator hs hk hv he t).symm⟩

end ZilberPink.Coordinates.Variation
