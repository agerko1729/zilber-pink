import ZilberPink.Recenter.Patch
import ZilberPink.Recenter.Points
import ZilberPink.Recenter.Ideals

/-!
# Patches in low rank and comparison at maximal orbit dimension
-/

/-!
## Arithmetic patches for integral variations on principal opens

At every center the filtration and the connection use the same
de Rham frame. The comparison to the Betti marking is analytic.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open AffinePrincipal Filter
open scoped Topology
noncomputable section

variable {d m r : ℕ} {p : PrimeChart.Pol d} (hp : p ≠ 0)
    {x : (obj p hp).X} (L : (obj p hp).M.ImmersedPlot (whole (obj p hp).X) x m)

/-- Rank two, including ramification and arbitrary pure weight. -/
theorem Compares.patch_two (V : Variation (obj p hp).M 2) (h : Compares V) :
    ∃ D : V.ArithmeticPatch L, D.i = x := by
  rcases (show 0 ≤ V.data.p (whole (obj p hp).X) from Int.natCast_nonneg _).eq_or_lt with hz | hz
  · exact V.exists_patch_of_period_zero hz.symm L
  obtain ⟨hi, lo, he⟩ := V.adjacent_of_positive_period hz
  have hh : V.label lo < V.label hi := by omega
  obtain ⟨F, hF⟩ := exists_normalized V x (V.polarized x x (V.covers x)).basis (fun _ => rfl)
  obtain ⟨R, ha, hn, hs, hc⟩ := (projective_two h hF hh).frame (hF.analytic lo hi)
  exact patch_of_plane hp V x hF hh ha hn hs hc L

/-- The ternary case uses the conic in the polarized flag space. -/
theorem Compares.patch_three (V : Variation (obj p hp).M 3) (h : Compares V) :
    ∃ D : V.ArithmeticPatch L, D.i = x := by
  rcases (show 0 ≤ V.data.p (whole (obj p hp).X) from Int.natCast_nonneg _).eq_or_lt with hz | hz
  · exact V.exists_patch_of_period_zero hz.symm L
  obtain ⟨lo, mid, hi, hl, hh⟩ := moving_indices hp V hz
  obtain ⟨C, F, hF, he⟩ := normalized_conic V x hl hh
  obtain ⟨R, ha, hn, hs, hc⟩ := (projective_conic h hF hl hh he).frame (hF.analytic mid hi)
  exact patch_of_symmetric hp V x hF hl hh he ha hn hs hc L

/-- No arithmetic realization hypothesis, weight restriction,
neatness or maximal rank of the period differential at the center is needed. -/
theorem exists_patch_small (ha : PrimeChart.ArithmeticProjection.Algebraic p)
    (V : Variation (obj p hp).M r) (hr : r ≤ 3) : ∃ D : V.ArithmeticPatch L, D.i = x := by
  rcases (show 0 ≤ V.data.p (whole (obj p hp).X) from Int.natCast_nonneg _).eq_or_lt with hz | hz
  · exact V.exists_patch_of_period_zero hz.symm L
  obtain ⟨i, j, he⟩ := V.adjacent_of_positive_period hz
  have hn : i ≠ j := by rintro rfl; omega
  have hh := compares_small hp ha V hr
  rcases (show r = 2 ∨ r = 3 by omega) with h | h <;> subst r
  · exact Compares.patch_two hp L V hh
  exact Compares.patch_three hp L V hh

/-- Only the moving summands are subject to the rank bound. -/
theorem exists_patch_sum (ha : PrimeChart.ArithmeticProjection.Algebraic p) {w : ℤ}
    (l : List (WeightedVariation (obj p hp).M w))
    (hr : ∀ U ∈ l, 0 < U.V.data.p (whole (obj p hp).X) → U.r ≤ 3) :
    ∃ D : (WeightedVariation.sum l).V.ArithmeticPatch L, D.i = x := by
  apply WeightedVariation.exists_patch_sum
  intro U hU
  rcases (show 0 ≤ U.V.data.p (whole (obj p hp).X) from Int.natCast_nonneg _).eq_or_lt with hz | hz
  · exact ⟨(U.V.exists_patch_of_period_zero hz.symm L).choose⟩
  exact ⟨(exists_patch_small hp L ha U.V (hr U hU hz)).choose⟩

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Polarization and projector transport in rank three

In de Rham coordinates the polarization is proportional to a fixed
rational form, even at a center where the orbit dimension drops.
For weight zero and a three-dimensional point Lie algebra, this
suffices to transport the projector.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open AffinePrincipal Matrix Filter Fuchsian.SpinSquare
open scoped Topology
noncomputable section

local notation "ι" => algebraMap ℚ ℂ
private abbrev Rat3 := Matrix (Fin 3) (Fin 3) ℚ

private theorem gram_scale (Q : Rat3) (u : ℂ) (A : Mat 3) :
    gram Q (u • A) = u^2 • gram Q A := by
  simp only [gram, transpose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, pow_two]

private theorem square_form (A : Mat 2) :
    (square A).transpose * conicForm * square A = A.det^2 • conicForm := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, square, conicForm, det_fin_two] <;> ring

private theorem conic_rat : ∃ G : Rat3, conicForm = G.map ι := by
  refine ⟨!![0, 0, 1; 0, -2, 0; 1, 0, 0], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [conicForm]

private theorem conic_gram {Q : Rat3} {C : Mat 3} {z : ℂ} (e : Fin 3 ≃ Fin 3)
    (he : gram Q C = z • conicForm.submatrix e e) (A : Mat 2) :
    gram Q (C * (square A).submatrix e e) = (z * A.det^2) • conicForm.submatrix e e := by
  let S := (square A).submatrix e e
  have h : gram Q (C*S) = S.transpose * gram Q C * S := by simp only [gram, transpose_mul, mul_assoc]
  rw [h, he, mul_smul_comm, smul_mul_assoc]
  change z • ((square A).transpose.submatrix e e * conicForm.submatrix e e *
    (square A).submatrix e e) = _
  rw [submatrix_mul_equiv, submatrix_mul_equiv, square_form, mul_smul]
  rfl

variable {d m : ℕ} {p : PrimeChart.Pol d} (hp : p ≠ 0)
    {x : (obj p hp).X} (L : (obj p hp).M.ImmersedPlot (whole (obj p hp).X) x m)

/-- The same rational form works throughout the patch, up to a nonzero scalar. -/
theorem ternary_gram (ha : PrimeChart.ArithmeticProjection.Algebraic p)
    (V : Variation (obj p hp).M 3) :
    ∃ D : V.ArithmeticPatch L, D.i = x ∧ ∃ G : Matrix (Fin 3) (Fin 3) ℚ,
      ∀ᶠ t in 𝓝 0, ∃ b : ℂ, b ≠ 0 ∧ gram (V.Q x) (D.c t)⁻¹ = b • G.map ι := by
  by_cases h : ∃ i j, V.label j < V.label i
  · obtain ⟨i, j, hij⟩ := h
    obtain ⟨lo, mid, hi, hl, hh⟩ := indices_of_lt hp V hij
    obtain ⟨C, F, hF, ⟨z, hz, hC⟩, he⟩ := normalized_conic_with_gram V x hl hh
    obtain ⟨R, hr, hn, hs, hc⟩ :=
      (projective_conic (compares_small hp ha V le_rfl) hF hl hh he).frame (hF.analytic mid hi)
    obtain ⟨e, he₀, he₁, he₂, D, hD, u, hu, hU⟩ :=
      patch_of_symmetric_with_matrix hp V x hF hl hh he hr hn hs hc L
    obtain ⟨G, hG⟩ := conic_rat
    refine ⟨D, hD, G.submatrix e e, ?_⟩
    filter_upwards [(analytic_det_frame D.analytic).continuousAt.eventually_ne D.invertible] with t ht
    let A := R ((back p (L.g t)).val - (back p x).val)
    let U := u t • (C * (square A).submatrix e e)
    have hct : D.c t = U⁻¹ := hU t
    have hunit : IsUnit U.det := by
      by_contra hbad
      rw [hct, nonsing_inv_apply_not_isUnit _ hbad] at ht
      exact ht (by rw [det_zero]; infer_instance)
    have hA : A.det ≠ 0 := by
      intro hbad
      apply hunit.ne_zero
      simp [U, det_mul, det_submatrix_equiv_self, det_square, hbad]
    refine ⟨u t^2 * (z * A.det^2), mul_ne_zero (pow_ne_zero _ (hu t)) (mul_ne_zero hz (pow_ne_zero _ hA)), ?_⟩
    rw [hct, nonsing_inv_nonsing_inv _ hunit, show U = u t • (C * (square A).submatrix e e) from rfl,
      gram_scale, conic_gram e (hC e he₀ he₁ he₂), smul_smul, hG]
    rfl
  push Not at h
  let A := fun _ : Vec d => (1 : Mat 3)
  have hs : ∀ᶠ t in 𝓝 0, ∀ q, step V.label (A t) q = step V.label (V.H x (shift x t)) q := by
    filter_upwards [(near_iff_shift x _).mp (V.openPatch x x (V.covers x))] with t ht
    have hn := (V.polarized x _ ht).basis
    apply steps_of_columns hn (by simp [A])
    intro j
    exact (mem_step_iff _ _ (isUnit_iff_ne_zero.mpr hn) _ _).mpr fun i hi => (hi (h j i)).elim
  have he (t v : Vec d) : form A t v = 0 := by
    have hd : derivativeAt A t v = 0 := by ext; simp [derivativeAt, A]
    simp [form, hd, A]
  obtain ⟨D, hD, u, hu, hU⟩ := patch_of_form_with_matrix hp V x (by decide)
    (A := A) (fun _ _ => analyticAt_const) (by simp [A]) hs (fun k i j => by
      simpa [he] using RegularOverAlgebraics.integerConstant (g := fun t => (back p x).val + t) 0) L
  refine ⟨D, hD, V.Q x, .of_forall fun t => ⟨u t^2, pow_ne_zero _ (hu t), ?_⟩⟩
  have hn : IsUnit (u t • (1 : Mat 3)).det := by simp [isUnit_iff_ne_zero, hu t]
  rw [hU, nonsing_inv_nonsing_inv _ hn, gram_scale]
  simp [gram]

private theorem gram_map (σ : ArithmeticAut) (Q G : Rat3) (T : Mat 3) (b : ℂ)
    (ht : T.det ≠ 0) (he : gram Q T⁻¹ = b • G.map ι) :
    gram Q (σ.toRingHom.mapMatrix T)⁻¹ = σ b • G.map ι := by
  let f := σ.toRingHom
  have hi : (f.mapMatrix T)⁻¹ = f.mapMatrix T⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [← map_mul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht), map_one]
  have hq (P : Rat3) : f.mapMatrix (P.map ι) = P.map ι := by
    ext i j
    exact map_ratCast f (P i j)
  have hT : f.mapMatrix T⁻¹.transpose = (f.mapMatrix T⁻¹).transpose := rfl
  have hu : f.mapMatrix (b • G.map ι) = σ b • G.map ι := by
    ext i j
    change f (b * (G i j : ℂ)) = f b * (G i j : ℂ)
    rw [map_mul, map_ratCast]
  have h := congrArg f.mapMatrix he
  simp only [gram, map_mul, hq, hT, hu] at h
  rw [hi]
  exact h

/-- All arithmetic conjugates of the central frame give similitudes
of the original flat polarization when compared with nearby frames. -/
theorem ternary_similitude (ha : PrimeChart.ArithmeticProjection.Algebraic p)
    (V : Variation (obj p hp).M 3) :
    ∃ D : V.ArithmeticPatch L, D.i = x ∧ ∀ᶠ t in 𝓝 0, ∀ σ : ArithmeticAut,
      (σ.toRingHom.mapMatrix (D.c 0))⁻¹ * D.c t ∈ similitudeGroup (V.Q x) := by
  obtain ⟨D, hD, G, hg⟩ := ternary_gram hp L ha V
  obtain ⟨a, ha', he⟩ := hg.self_of_nhds
  refine ⟨D, hD, ?_⟩
  filter_upwards [hg, (analytic_det_frame D.analytic).continuousAt.eventually_ne D.invertible]
    with t h ht σ
  obtain ⟨b, hb, he'⟩ := h
  let A := σ.toRingHom.mapMatrix (D.c 0)
  have hA : A.det ≠ 0 := by
    rw [show A = σ.toRingHom.mapMatrix (D.c 0) from rfl, ← RingHom.map_det, map_ne_zero]
    exact D.invertible
  have hm : gram (V.Q x) A⁻¹ = (σ a / b) • gram (V.Q x) (D.c t)⁻¹ := by
    rw [gram_map σ _ _ _ _ D.invertible he, he', smul_smul, div_mul_cancel₀ _ hb]
  have hc (T : Mat 3) : gram (V.Q x) (T * D.c t) = (D.c t).transpose * gram (V.Q x) T * D.c t :=
    by simp only [gram, transpose_mul, mul_assoc]
  refine ⟨?_, σ a / b, div_ne_zero ((map_ne_zero σ).mpr ha') hb, ?_⟩
  · rw [det_mul]
    exact mul_ne_zero (A.isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr hA)).ne_zero ht
  change gram (V.Q x) (A⁻¹ * D.c t) = _
  rw [hc, hm, mul_smul_comm, smul_mul_assoc, ← hc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht)]
  simp [gram]

private theorem full_skew {w : ℤ} {a : Fin 3 → ℤ} {Q : Rat3} {C : Mat 3}
    (h : Polarized w a Q C) (hw : w = 0)
    (hr : Module.finrank ℂ (lieSpace (rational_pointGroup w a C h.basis)) = 3) :
    lieSpace (rational_pointGroup w a C h.basis) = Joint.skew (Q.map ι) := by
  subst w
  exact Submodule.eq_of_le_of_finrank_le (Joint.lie_skew h) ((Joint.skew_bound h).trans_eq hr.symm)

theorem ternary_normalizing (ha : PrimeChart.ArithmeticProjection.Algebraic p)
    (V : Variation (obj p hp).M 3) (hw : V.weight = 0)
    (hr : Module.finrank ℂ (V.pointLieSpace x) = 3) :
    ∃ D : V.ArithmeticPatch L, D.i = x ∧ Normalizing (B := obj p hp) D := by
  obtain ⟨D, hD, h⟩ := ternary_similitude hp L ha V
  have he : V.pointLieSpace x = Joint.skew ((V.Q x).map ι) := full_skew (V.polarized x x (V.covers x)) hw hr
  refine ⟨D, hD, h.mono fun t ht σ => ?_⟩
  rw [he]
  exact normalizes_skew (ht σ)
end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## The moving adjoint on an arithmetic principal open

Assume each complex simple ideal of the monodromy Lie algebra
is rational and three-dimensional. Neat moving monodromy or
generation by unipotents ensures that loops preserve each ideal.
There is an arithmetic patch at every point. When the moving
point orbit has full dimension, a single patch gives exact
projector transport for every projection of the arithmetic
envelope. At rank drops see the comparison on the envelope in
`Recenter.Projectors`.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open AffinePrincipal Fuchsian.SpinSquare.Dimension
noncomputable section

open scoped Topology

/-- In the chosen frame the central point Lie projector has locally constant
algebraic coefficients. The same statement works on any base with a
normalizing patch in the central marking. -/
theorem Normalizing.constant_projector {B : ModelObj} {r m : ℕ} {x : B.X}
    {V : Variation B.M r} {L : B.M.ImmersedPlot (whole B.X) x m} {E : V.ArithmeticPatch L}
    (h : Normalizing (B := B) E) :
    let T := fun t => (EndHodge.action (EndHodge.action (E.c t))).mulVec (V.gradingVector x)
    (∀ i, IsAlgebraic ℚ (T 0 i)) ∧ (∀ᶠ t in 𝓝 0, T t = T 0) := by
  intro T
  have hm : ∀ᶠ t in 𝓝 0, ∀ σ : ArithmeticAut, T t = σ ∘ T 0 :=
    h.mono fun t ht σ => V.gradingVector_conjugate x σ E.invertible (ht σ)
  constructor
  · intro i
    refine LowerDimension.algebraic_of_local_fixed (.of_forall fun y hy => ?_)
    obtain ⟨σ, rfl⟩ := hy
    exact congrFun (hm.self_of_nhds σ).symm i
  exact hm.mono fun t ht => (ht 1).trans (hm.self_of_nhds 1).symm

private theorem invariant_ideals {B : ModelObj} {r : ℕ} {V : Variation B.M r} {z : B.X}
    (D : V.MonodromySplit B.smooth z)
    (hg : D.moving.variation.UnipotentGenerators z ∨ NeatLevel (D.moving.variation.monodromyGroup z))
    (J : LieIdeal ℂ (D.movingLie ℂ)) (hJ : IsAtom J) :
    ∀ g ∈ D.moving.variation.monodromyGroup z, Set.MapsTo g.l.mulVec (D.idealCoordinates J) (D.idealCoordinates J) :=
  hg.elim (D.preserves_ideal_of_unipotent_generators J hJ) (D.preserves_ideal_of_neat J hJ)

variable {d r m : ℕ} {p : PrimeChart.Pol d} (hp : p ≠ 0) {x z : (obj p hp).X}
    (L : (obj p hp).M.ImmersedPlot (whole (obj p hp).X) x m)
    (ha : PrimeChart.ArithmeticProjection.Algebraic p) {V : Variation (obj p hp).M r}
    (D : V.MonodromySplit (obj p hp).smooth z)
    (h : TernaryIdeals (A := obj p hp) D)
    (hg : D.moving.variation.UnipotentGenerators z ∨ NeatLevel (D.moving.variation.monodromyGroup z))

include ha h hg

/-- The patch uses the marking of its center, including at rank drops. -/
theorem exists_patch_adjoint :
    ∃ E : D.moving.variation.ArithmeticPatch L, E.i = x :=
  patch_of_ideals (B := obj p hp) D h (invariant_ideals (B := obj p hp) D hg)
    (fun W _ => ⟨(exists_patch_small hp L ha W le_rfl).choose⟩)

/-- At maximal moving orbit rank one patch works for every projection
of the arithmetic envelope. -/
theorem exists_patch_matching_adjoint
    (hx : D.moving.variation.pointOrbitRank x = D.moving.variation.data.a (whole (obj p hp).X)) :
    ∃ E : D.moving.variation.ArithmeticPatch L, E.i = x ∧ Normalizing (B := obj p hp) E ∧
      ∀ P : ProjectiveModel.FieldProjection (stable p ha hp) L,
        (E.projectorPatch (B := obj p hp)).AllConjugatesMatch P (D.moving.variation.gradingVector x) := by
  obtain ⟨E, hi, hn⟩ := normalizing_of_ideals (B := obj p hp) (L := L) D h
    (invariant_ideals (B := obj p hp) D hg) (ternary_normalizing hp L ha) hx
  exact ⟨E, hi, hn, hn.allConjugatesMatch hi⟩

end
end ZilberPink.Coordinates.FlagJets.Recenter
