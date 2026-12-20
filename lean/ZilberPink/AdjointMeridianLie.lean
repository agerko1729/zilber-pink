import ZilberPink.AdjointMeridianDyadic

/-! A joint arithmeticity test on centralizers inside the original monodromy Lie algebra. -/

namespace ZilberPink.GroupRigidity

open Set Filter Function Matrix Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open Arithmetic Trace AffineLine RiemannCover.Inertia Module

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {m : ℕ}
    {M : ProjectiveModel X m} {V : Variation M r} {hs : M.Smooth} {z : X}

def lieCodim (V : Variation M r) (z : X) (T : Mat r) : ℕ :=
  finrank ℂ ((Scott.commutator T T).domRestrict (lieSpace (V.rational_algebraicMonodromy z))).range

theorem lieCodim_eq_rank (D : V.MonodromySplit hs z) {T : Mat r} {A : Mat D.s}
    (ht : T.det ≠ 0) (ha : D.E.Acts T A) : lieCodim V z T = (A-1).rank := by
  let L := (Scott.commutator T T).domRestrict (D.movingLie ℂ).toSubmodule
  let e := D.movingLieEquiv ℂ
  have hk : (A-1).mulVecLin.ker = L.ker.comap e.toLinearMap := by
    ext v
    change (A-1).mulVec v = 0 ↔ T * D.E.asMatrix ℂ v - D.E.asMatrix ℂ v * T = 0
    rw [sub_mulVec,one_mulVec,sub_eq_zero,sub_eq_zero,ha v]
    refine ⟨fun h => by rw [h],fun h => (D.E.left_asMatrix ℂ).injective ?_⟩
    exact ((isUnit_iff_isUnit_det T).mpr (isUnit_iff_ne_zero.mpr ht)).mul_right_cancel h
  have hh : finrank ℂ (A-1).mulVecLin.ker = finrank ℂ L.ker := by
    rw [hk,Submodule.comap_equiv_eq_map_symm]
    exact e.symm.finrank_map_eq _
  have h₁ := (A-1).mulVecLin.finrank_range_add_finrank_ker
  have h₂ := L.finrank_range_add_finrank_ker
  have he : finrank ℂ (Fin D.s → ℂ) = finrank ℂ (D.movingLie ℂ).toSubmodule := e.finrank_eq
  have h : finrank ℂ L.range = (A-1).rank := by
    rw [hh] at h₁
    exact add_right_cancel ((h₂.trans he.symm).trans h₁.symm)
  unfold L at h
  rw [D.movingLie_complex] at h
  exact h

theorem lieCodim_piMatrices (D : V.MonodromySplit hs z) (g : M.Loops z) :
    lieCodim V z (V.piMatrices (M.point z) g) = (D.moving.variation.piMatrices (M.point z) g-1).rank :=
  lieCodim_eq_rank D ((isUnit_iff_isUnit_det _).mp ((Group.isUnit g).map (V.piMatrices (M.point z)))).ne_zero
    (D.acts_piMatrices g)

theorem arithmetic_of_lieCodim {P : Finset ℂ} {x : Space P} (V : Variation (model P) r)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (hx : IsAlgebraic ℚ (planePoint x).val)
    {n : ℕ} (b : MeridianCircuit (planePoint x) n)
    (hr : ∑ i, lieCodim V x (V.loopMatrices (classicalLine P) (planePoint x) (b.loop i)) ≤
      2 * V.monodromyDimension x) :
    Fuchsian.ArithmeticConnection V ∧ (traceOrbit (galoisAction hp hx) (matrixTrace (V.dyadicPi x))).Finite := by
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth (smooth P) x
  have he (i : Fin n) : b.loop i = planeLoops x (circuitLoop b i) :=
    ((MulEquiv.ofBijective (planeLoops x) (planeLoops_bijective x)).apply_symm_apply _).symm
  have ht : ∑ i, (D.moving.variation.loopMatrices (classicalLine P) (planePoint x) (b.loop i)-1).rank ≤ 2*D.s := by
    simpa only [he,planeLoops_matrix,lieCodim_piMatrices D,D.rank_eq] using hr
  exact ⟨arithmeticConnection b D hp hx ht,finite_traceOrbit D hp hx b ht⟩

end
end ZilberPink.GroupRigidity
