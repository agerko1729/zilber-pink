import ZilberPink.BKUFieldLineSmall
import ZilberPink.BKUFieldRank
import ZilberPink.RepresentativeObstruction
import ZilberPink.SpinFullMonodromy
import ZilberPink.BKUFieldPositiveMatch
import ZilberPink.BKUFieldSpecials
import ZilberPink.SpinFieldLowRank
import ZilberPink.UpperChartsArithmeticPoints

/-!
# Exact matching at transcendental parameters of moving binary systems

On the algebraically punctured line a transcendental parameter
generates the entire line as its arithmetic envelope. Arithmeticity
of the special loci in low rank then gives positive point orbit rank
for any binary variation of positive period dimension. Its Lie
projector is fixed by every comparison. In particular the local
matching and reality conditions both hold.
-/

/-!
## The point Lie projector in positive orbit rank for a binary variation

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

/-! ## The test for binary systems -/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology
noncomputable section

namespace Variation.ArithmeticPatch

variable {B : ModelObj} {r s : ℕ} {V : Variation B.M r} {hb : B.M.StableOverAlgebraics}
    {x : B.X} {L : B.M.ImmersedPlot (whole B.X) x s}
    (D : V.ArithmeticPatch L) (P : ProjectiveModel.FieldProjection hb L)

theorem regular_projector_of_top (h : V.pointLieSpace x = ⊤) :
    CovariantRow.Regular P.C (D.projectorPatch.transported P (V.gradingVector x)) := by
  intro i
  obtain ⟨q, hq⟩ := V.gradingVector_rational x i
  have hv : IsAlgebraic ℚ (V.gradingVector x i) := hq ▸ isAlgebraic_algebraMap q
  apply (Fuchsian.regular_constant hv).congr
  exact (D.transported_projector_of_top P h).mono fun _ he => congrFun he.symm i

theorem projectorMatch_of_top (h : V.pointLieSpace x = ⊤) :
    D.projectorPatch.FirstOrderMatch P (V.gradingVector x) ∧
      D.projectorPatch.FirstOrderReal P (V.gradingVector x) := by
  have hr := D.regular_projector_of_top P h
  exact ⟨D.projectorPatch.firstOrderMatch_of_regular P hr,
    (D.projectorPatch.parallel_of_regular P hr).firstOrderReal (V.gradingVector_real x)⟩

end Variation.ArithmeticPatch

namespace AffineLine

variable {F : Finset ℂ} {x : Space F} (hp : ∀ t ∈ F, IsAlgebraic ℚ t)

theorem envelope_of_transcendental (h : (model F).StableOverAlgebraics)
    (hx : ¬ IsAlgebraic ℚ (coord x)) : h.envelope (ZilberPink.point x) = whole (Space F) := by
  by_contra hn
  obtain ⟨z, he⟩ := eq_point_of_lt_curve (smooth F).1 (sdim_whole F).le hn
  have ht := h.le_envelope (ZilberPink.point x) (mem_singleton x)
  rw [he] at ht
  change x = z at ht
  subst z
  exact hx ((singleton_defined_iff h x).mp ((h.envelope_eq_iff (ZilberPink.point x)).mp he))

variable {V : Variation (model F) 2} (hm : 0 < V.data.p (whole (Space F)))
    (hx : ¬ IsAlgebraic ℚ (coord x))

include hp hm hx in
theorem pointLieSpace_two_of_transcendental : V.pointLieSpace x = ⊤ := by
  let hb := stable_of_algebraic hp
  have h := Fuchsian.SpinSquare.PointField.specials_low_rank (V:=V) hp (by norm_num)
  have he := (Variation.arithmeticSpecials_iff_point_envelope (B:=ClosedFamily.plane F) hb).mp h x
  rw [envelope_of_transcendental hb hx] at he
  exact V.pointLieSpace_eq_top_two (he.symm ▸ hm.trans_le (V.period_le_domain _))

variable {s : ℕ} {L : (model F).ImmersedPlot (whole (Space F)) x s}
    (D : V.ArithmeticPatch L) (P : ProjectiveModel.FieldProjection (stable_of_algebraic hp) L)

include hm hx in
theorem transported_projector_two :
    (D.projectorPatch (B:=ClosedFamily.plane F)).transported P (V.gradingVector x) =ᶠ[𝓝 0]
      fun _ => V.gradingVector x :=
  D.transported_projector_of_top (B:=ClosedFamily.plane F) P (pointLieSpace_two_of_transcendental hp hm hx)

include hm hx in
theorem allConjugatesMatch_two :
    (D.projectorPatch (B:=ClosedFamily.plane F)).AllConjugatesMatch P (V.gradingVector x) :=
  (D.projectorPatch (B:=ClosedFamily.plane F)).allConjugatesMatch_of_regular P
    (D.regular_projector_of_top (B:=ClosedFamily.plane F) P (pointLieSpace_two_of_transcendental hp hm hx))

include hm hx in
theorem projectorMatch_two :
    (D.projectorPatch (B:=ClosedFamily.plane F)).FirstOrderMatch P (V.gradingVector x) ∧
      (D.projectorPatch (B:=ClosedFamily.plane F)).FirstOrderReal P (V.gradingVector x) :=
  D.projectorMatch_of_top (B:=ClosedFamily.plane F) P (pointLieSpace_two_of_transcendental hp hm hx)

end AffineLine
end
end ZilberPink.Coordinates
