import ZilberPink.BKUFieldRank
import ZilberPink.RepresentativeObstruction
import ZilberPink.SpinFullMonodromy

/-!
# The point Lie projector in positive orbit rank for a binary variation

The grading and the identity are independent kernel vectors for
the bracket with the grading. Positive orbit rank accounts for the
other two matrix directions. Thus the projector is the identity,
which every invertible comparison fixes by conjugation.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Module EndHodge
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n} {x : X}

theorem pointLieSpace_eq_top_two (V : Variation M 2) (hp : 0 < V.pointOrbitRank x) :
    V.pointLieSpace x = ⊤ := by
  have hw : V.weight ≠ 0 := by
    intro h
    rw [V.pointOrbitRank_zero_small_weight_zero h le_rfl x] at hp
    exact lt_irrefl _ hp
  let U := V.pointLieSpace x
  let A := grade V.weight V.label (V.H x x)
  let f := GradeProjection.bracket A
  let hB := V.polarized x x (V.covers x)
  have he : (finrank ℂ (U.map f) : ℤ) = 2 * V.pointOrbitRank x :=
    grading_orbit_rank _ hB (torus_le_pointGroup _ _ _)
  have hA : A ∈ U ⊓ f.ker := ⟨grade_mem_lie _ _ _ hB.basis, sub_self _⟩
  have h₁ : (1 : Mat 2) ∈ U ⊓ f.ker := by
    refine ⟨one_mem_lie_of_weight_ne_zero hw _ _ hB.basis, ?_⟩
    change A * 1 - 1 * A = 0
    rw [mul_one, one_mul, sub_self]
  have hn : A ∉ Submodule.span ℂ {(1 : Mat 2)} := by
    intro ha
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ha
    have hz : U.map f = ⊥ := by
      apply bot_unique
      rintro _ ⟨T, _, rfl⟩
      change A * T - T * A = 0
      rw [← hc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_self]
    rw [hz, finrank_bot] at he
    omega
  have hh : Submodule.span ℂ {(1 : Mat 2)} < U ⊓ f.ker :=
    lt_of_le_of_ne (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h₁)) (fun h => hn (h.symm ▸ hA))
  have hdim := Submodule.finrank_lt_finrank_of_lt hh
  rw [finrank_span_singleton (one_ne_zero : (1 : Mat 2) ≠ 0)] at hdim
  have hd := Filtered.map_add_kernel f U
  change U = ⊤
  apply Submodule.eq_of_le_of_finrank_le le_top
  rw [finrank_top, show finrank ℂ (Mat 2) = 4 by simp [Mat, finrank_matrix]]
  omega

theorem gradingVector_of_top (V : Variation M r) (h : V.pointLieSpace x = ⊤) :
    V.gradingVector x = pack (1 : Mat (r*r)) := by
  have he : (V.gradingProjector x).val = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [Matrix.one_mulVec]
    apply (V.gradingProjector x).fixes
    rw [mem_subspace, h]
    exact Submodule.mem_top
  rw [gradingVector, he]

namespace ArithmeticPatch

variable {B : ModelObj} {s : ℕ} {V : Variation B.M r} {hb : B.M.StableOverAlgebraics}
    {x : B.X} {L : B.M.ImmersedPlot (whole B.X) x s}
    (D : V.ArithmeticPatch L) (P : ProjectiveModel.FieldProjection hb L)

/-- A full point Lie algebra gives constant transport for any arithmetic
comparison, including one using a different original marking. -/
theorem transported_projector_of_top (h : V.pointLieSpace x = ⊤) :
    D.projectorPatch.transported P (V.gradingVector x) =ᶠ[𝓝 0] fun _ => V.gradingVector x := by
  rw [V.gradingVector_of_top h]
  have hi := (analytic_det_frame D.remark.analytic).continuousAt.eventually_ne D.remark.invertible
  filter_upwards [P.tendsto.eventually hi] with t ht
  let A := action (D.remark.c (P.f t))
  have hA : A.det ≠ 0 := action_det_ne ht
  apply (unpackEquiv (r*r)).injective
  change unpack ((action A).mulVec (pack 1)) = unpack (pack 1)
  rw [action, unpack_mulVec, unpack_pack, mul_one, A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hA)]

end ArithmeticPatch
end
end ZilberPink.Coordinates.Variation
