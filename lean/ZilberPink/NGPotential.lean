import ZilberPink.NAPencil
import ZilberPink.NFPower
import ZilberPink.FATransport

/-!
# A bounded potential for transported splittings
-/

namespace ZilberPink.Coordinates.FixedPart.Pencil

open SplitAnalytic FiniteMonodromy

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} (D : Pencil w a)
    {Q : Matrix (Fin r) (Fin r) ℚ} {A B : Mat r} {v : Vec r}

noncomputable def potential (Q : Matrix (Fin r) (Fin r) ℚ) (B : Mat r) (v : Vec r) : ℝ :=
  boundedPower D.e (D.total Q B v)

theorem potential_congr (h : ∀ p ∈ D.edges, (projector a A p).mulVec v = (projector a B p).mulVec v) :
    D.potential Q A v = D.potential Q B v :=
  congrArg (boundedPower D.e) (Finset.sum_congr rfl fun p hp => by rw [h p hp])

theorem potential_nonpos (hD : D.Good) (hB : Polarized w a Q B) (hv : star v = v) (hn : v ≠ 0) :
    D.potential Q B v ≤ 0 :=
  neg_nonpos.mpr (Real.rpow_nonneg (hD Q B hB v hv hn).1.le _)

end ZilberPink.Coordinates.FixedPart.Pencil

namespace ZilberPink.Coordinates.Variation

open Set Filter SplitAnalytic FiniteMonodromy FixedPart
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (D : Pencil V.weight V.label) {x y z : X} {v : Vec r}

noncomputable def transportPotential (γ : Path (M.point x) (M.point z)) (v : Vec r) : ℝ :=
  D.potential (V.Q z) (V.transportedFrame γ).val v

theorem markedPotential_eq (γ : Path (M.point x) (M.point z)) (v : Vec r) (y : X) :
    D.potential (V.Q z) ((V.transportChange γ).l * V.H x y) v =
      D.potential (V.Q x) (V.H x y) ((V.transportChange γ).v.mulVec v) := by
  simp only [Pencil.potential, Pencil.total, V.marked_projection_energy]

theorem transportPotential_eq (γ : Path (M.point x) (M.point z)) (v : Vec r) :
    V.transportPotential D γ v = D.potential (V.Q x) (V.H x x) ((V.transportChange γ).v.mulVec v) :=
  V.markedPotential_eq D γ v x

theorem potential_from_center (hy : y ∈ V.connectedPatch x) (η : Path (M.point y) (M.point z)) (v : Vec r) :
    ∃ γ : Path (M.point x) (M.point z), V.transportPotential D η v =
      D.potential (V.Q x) (V.H x y) ((V.transportChange γ).v.mulVec v) := by
  obtain ⟨γ, he⟩ := V.projection_from_center hy η
  exact ⟨γ, (D.potential_congr fun p _ => he v p).trans (V.markedPotential_eq D γ v y)⟩

theorem realizes_potential (hy : y ∈ V.connectedPatch x) (γ : Path (M.point x) (M.point z)) (v : Vec r) :
    ∃ η : Path (M.point y) (M.point z), V.transportPotential D η v =
      D.potential (V.Q x) (V.H x y) ((V.transportChange γ).v.mulVec v) := by
  obtain ⟨η, he⟩ := V.realizes_transported_pieces hy γ
  refine ⟨η, (D.potential_congr ?_).trans (V.markedPotential_eq D γ v y)⟩
  exact fun p _ => proj_eq (V.polarized_transportedFrame η).basis
    (V.polarized_in_marking γ (V.connectedPatch_subset x hy)).basis he p v

variable [IrreducibleSpace X]

theorem continuousAt_markedPotential (hs : M.Smooth) (hD : D.Good) (x : X)
    (hv : star v = v) (hn : v ≠ 0) :
    ContinuousAt (fun t => D.potential (V.Q x) (V.H x (M.value t)) v) (M.point x) := by
  have hc : ContinuousAt (fun t => D.total (V.Q x) (V.H x (M.value t)) v) (M.point x) :=
    tendsto_finsetSum D.edges fun p _ => continuousAt_const.mul
      (continuous_energy.continuousAt.comp (V.continuousAt_marked_projection hs x v p))
  have h := (hD _ _ (V.polarized x x (V.covers x)) v hv hn).1
  exact (Real.hasDerivAt_rpow_const (p := -D.e) (Or.inl h.ne')).neg.continuousAt.comp_of_eq hc rfl

end ZilberPink.Coordinates.Variation
