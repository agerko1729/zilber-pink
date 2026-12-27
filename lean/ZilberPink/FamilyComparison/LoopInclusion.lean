import ZilberPink.MatchingLieInclusion
import ZilberPink.ComparisonTraceAction
import ZilberPink.JointDominanceSum
import ZilberPink.AdjointTraceSpread
import ZilberPink.RelativeLinePoint
import ZilberPink.JointDominanceCombine
import ZilberPink.MatchingLieCorrespondence
import ZilberPink.BKUAnchorSimplePullback
import ZilberPink.MultisectionDominant
import ZilberPink.MatchingLieNonmeagre
import ZilberPink.FilteredLie.Curves

/-!
# Faithfulness on monodromy Lie and finite trace orbits

A linear comparison of loop matrices, injective on monodromy Lie,
embeds the source moving adjoint in the target moving adjoint as
a representation of the entire fundamental group.
-/

namespace ZilberPink.Coordinates

open Set Function
noncomputable section

variable {A : ModelObj} {z : A.X} {r s : ℕ} {V : Variation A.M r} {W : Variation A.M s}

namespace Variation

open private act_loop from ZilberPink.ComparisonTraceAction

theorem LoopMap.moving_inclusion_of_injOn {F : Mat r →ₗ[ℂ] Mat s}
    (h : V.LoopMap W z F) (hi : InjOn F (lie (V.algebraicMonodromy z)))
    (E : V.MonodromySplit A.smooth z) (D : W.MonodromySplit A.smooth z) :
    D.moving.variation.LoopInclusion (A := A) E.moving.variation z := by
  let J := lieSpace (V.rational_algebraicMonodromy z)
  obtain ⟨P, _, hj, hP⟩ := E.E.exists_adjoint_inclusion D.E (J := J) E.monodromy F
    (fun σ _ hv => (h.rational σ (V.lie_le_loopSpan z hv)).2)
    (by rw [D.monodromy, show J.map F = _ from h.map_lie]; exact le_rfl) hi
  refine ⟨P, hj, fun g => ?_⟩
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g at hγ
  subst g
  let U := (V.transportChange γ).l
  let T := (W.transportChange γ).l
  have hu : U ∈ V.algebraicMonodromy z := mem_matrixClosure _ ⟨γ, rfl⟩
  let H := V.rational_algebraicMonodromy z
  have hn : U ∈ normalizer J := H.groupNormalizer_le
    ⟨H.det_ne hu, fun X hx => H.mul_mem _ (H.mul_mem U hu X hx) _ (H.inv_mem hu)⟩
  have hp := hP U T (fun X hx => ⟨hn.2 X hx, act_loop h γ (V.lie_le_loopSpan z hx)⟩)
  have he : E.E.Ad U = (E.moving.variation.transportChange γ).l := by
    unfold U
    rw [← V.based_loop A.smooth z γ]
    exact E.moving.Ad_transport γ
  have hd : D.E.Ad T = (D.moving.variation.transportChange γ).l := by
    unfold T
    rw [← W.based_loop A.smooth z γ]
    exact D.moving.Ad_transport γ
  rw [he, hd] at hp
  exact hp.symm

open HodgeSum in
theorem directSum_loopInclusion_left (V : Variation A.M r) (W : Variation A.M s)
    (hw : V.weight = W.weight) (z : A.X) :
    (V.directSum W hw).LoopInclusion (A := A) V z := by
  let P := projLeft r s
  have he : P.sectionMap.transpose * P.q.transpose = 1 := by
    rw [← Matrix.transpose_mul, P.right_inv, Matrix.transpose_one]
  refine ⟨P.q.transpose, fun u v h => ?_, fun g => ?_⟩
  · simpa only [Matrix.mulVec_mulVec, he, Matrix.one_mulVec] using
      congrArg P.sectionMap.transpose.mulVec h
  rw [V.directSum_pi W hw g]
  let U := V.piMatrices (A.M.point z) g
  let T := W.piMatrices (A.M.point z) g
  have h : (block U.transpose T.transpose).transpose = block U T := by
    ext i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Matrix.transpose_apply, block_ll, block_lr, block_rl, block_rr]
  have hp := congrArg Matrix.transpose (project_left U.transpose T.transpose)
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, h] using hp

theorem StableBetti.of_inclusion (h : V.StableBetti (A := A) z)
    (hi : V.LoopInclusion (A := A) W z) : W.StableBetti (A := A) z := by
  obtain ⟨B, hB, f, hf, t, ρ, X, hx, hX⟩ := h
  obtain ⟨Y, hy, hY⟩ := hi
  refine ⟨B, hB, f, hf, t, ρ, X * Y, ?_, fun g => ?_⟩
  · exact fun _ _ he => hy (hx (by simpa only [Matrix.mulVec_mulVec] using he))
  rw [← Matrix.mul_assoc, hX, Matrix.mul_assoc, hY, Matrix.mul_assoc]

end Variation

namespace FaithfulSpread

theorem finite_of_injOn_monodromy_lie (D : FaithfulSpread A z)
    {F : Mat r →ₗ[ℂ] Mat s} (h : V.LoopMap W z F)
    (hi : InjOn F (lie (V.algebraicMonodromy z))) (hw : D.FiniteTraceOrbit W) :
    D.FiniteTraceOrbit V := by
  obtain ⟨P⟩ := V.exists_monodromySplit_smooth A.smooth z
  obtain ⟨Q⟩ := W.exists_monodromySplit_smooth A.smooth z
  have hQ := (D.finite_iff_stableBetti _ z).mp ((D.finite_moving_iff Q).mpr hw)
  have hP := hQ.of_inclusion (h.moving_inclusion_of_injOn (A := A) hi P Q)
  exact (D.finite_moving_iff P).mp ((D.finite_iff_stableBetti _ z).mpr hP)

end FaithfulSpread
end
end ZilberPink.Coordinates

/-!
## Loop inclusions on matching correspondences

A quotient map on loop matrices induces a surjection on monodromy
Lie. The complement theorem for polarized variations lifts the
quotient adjoint to a subrepresentation. For the opposite projection
of a matching pair we use injectivity at a generic joint point.
-/

namespace ZilberPink.Coordinates

open Set Function HodgeSum
noncomputable section

variable {A B C : ModelObj} {z : A.X} {r s : ℕ}

namespace Variation

open private act_loop from ZilberPink.ComparisonTraceAction

theorem LoopMap.moving_inclusion {V : Variation A.M r} {W : Variation A.M s}
    {F : Mat r →ₗ[ℂ] Mat s} (h : V.LoopMap W z F)
    (E : V.MonodromySplit A.smooth z) (D : W.MonodromySplit A.smooth z) :
    E.moving.variation.LoopInclusion (A := A) D.moving.variation z := by
  apply D.exists_inclusion_of_adjoint (A := A) E.moving.variation (F.comp E.E.basisMap)
  · rw [LinearMap.range_comp, IntegralEmbedding.basisMap_range E.monodromy, h.map_lie]
  intro g v
  rw [LinearMap.comp_apply, E.moving.basis_pi, LinearMap.comp_apply]
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g at hγ
  subst g
  change F ((V.transportChange γ).l * E.E.basisMap v * (V.transportChange γ.symm).l) =
    (W.transportChange γ).l * F (E.E.basisMap v) * (W.transportChange γ.symm).l
  rw [V.transportChange_symm_l, W.transportChange_symm_l,
    ← Matrix.inv_eq_right_inv (V.transportChange γ).lv, ← Matrix.inv_eq_right_inv (W.transportChange γ).lv]
  exact act_loop h γ (V.lie_le_loopSpan z (IntegralEmbedding.basisMap_mem E.monodromy v))

theorem MonodromySplit.loopInclusion_of_pullback {V : Variation B.M r}
    {f : A.X → B.X} {hf : A.M.RegularInCharts B.M f} (D : V.MonodromySplit B.smooth (f z))
    (E : (V.pullback hf).MonodromySplit A.smooth z) :
    (D.moving.variation.pullback hf).LoopInclusion (A := A) E.moving.variation z := by
  apply E.exists_inclusion_of_adjoint (A := A) (D.moving.variation.pullback hf) D.E.basisMap
  · rw [IntegralEmbedding.basisMap_range D.monodromy]
    exact V.lie_monodromy_pullback_le hf z
  intro g v
  rw [D.moving.variation.piMatrices_pullback, V.piMatrices_pullback]
  change D.E.basisMap ((D.moving.variation.piMatrices (B.M.point (f z)) (hf.loops z g)).mulVec v) =
    V.piMatrices (B.M.point (f z)) (hf.loops z g) * D.E.basisMap v * V.piMatrices (B.M.point (f z)) (hf.loops z g⁻¹)
  rw [D.moving.basis_pi, _root_.map_inv (hf.loops z)]

end Variation

namespace WeightedVariation

variable {w : ℤ} (V : WeightedVariation A.M w) (W : WeightedVariation B.M w)
    {f : C.X → A.X} {g : C.X → B.X} (hf : C.M.RegularInCharts A.M f) (hg : C.M.RegularInCharts B.M g)

theorem loopInclusion_of_matching_correspondence (hd : DenseRange f)
    (hm : ∀ t, V.OrbitMatch W (f t) (g t)) :
    ∃ (o : C.X) (D : V.V.MonodromySplit A.smooth (f o)) (E : W.V.MonodromySplit B.smooth (g o)),
      (E.moving.variation.pullback hg).LoopInclusion (A := C) (D.moving.variation.pullback hf) o := by
  let U := pullback hf V
  let T := pullback hg W
  let J := (U.plus T).V
  obtain ⟨o, _, ho⟩ := (J.group_isGreatest (whole C.X)).1
  let P := projLeft U.r T.r
  let Q := projRight U.r T.r
  have hw := U.weight.trans T.weight.symm
  have hQ : J.ChartQuotient T.V o o Q o :=
    ⟨J.covers o, T.V.covers o, U.V.directSum_compatible_right T.V hw (J.covers o)⟩
  have hi := hQ.injOn_monodromy_lie C.smooth hw ho (hm o)
  have hL : J.LoopMap U.V o P.l := by
    intro γ
    rw [show (J.transportChange γ).l = _ from U.V.directSum_transport T.V hw γ]
    exact P.l_eq (project_left _ _)
  have hR : J.LoopMap T.V o Q.l := by
    intro γ
    rw [show (J.transportChange γ).l = _ from U.V.directSum_transport T.V hw γ]
    exact Q.l_eq (project_right _ _)
  obtain ⟨D⟩ := V.V.exists_monodromySplit_smooth A.smooth (f o)
  obtain ⟨E⟩ := W.V.exists_monodromySplit_smooth B.smooth (g o)
  obtain ⟨R⟩ := U.V.exists_monodromySplit_smooth C.smooth o
  obtain ⟨S⟩ := T.V.exists_monodromySplit_smooth C.smooth o
  obtain ⟨L⟩ := J.exists_monodromySplit_smooth C.smooth o
  have he : (V.V.pullback hf).monodromySpace o = V.V.monodromySpace (f o) :=
    congrArg EndHodge.subspace (V.V.pullback_monodromy_lie_of_dense hf hd o)
  exact ⟨o, D, E, (E.loopInclusion_of_pullback (A := C) (B := B) S).trans
    ((hR.moving_inclusion_of_injOn (A := C) hi L S).trans
      ((hL.moving_inclusion (A := C) L R).trans (D.loopInclusion_pullback R he)))⟩

end WeightedVariation
end
end ZilberPink.Coordinates

/-!
## A moving loop realization on a dense open

A dominant auxiliary correspondence with a loop inclusion suffices.
Pass to a finite covering multisection over a nonempty Zariski open.
The arithmetic target itself need not be dominated.
-/

namespace ZilberPink.Coordinates

open Set Function Topology
noncomputable section

variable {A B C : ModelObj} {r : ℕ}

namespace Variation

def GenericMovingRealization (V : Variation A.M r) : Prop :=
  ∃ P : SmoothPiece A (whole A.X), Nonempty ((V.pullback P.regular).MovingLoopRealization P.B.smooth)

theorem genericRealization_of_dominant_inclusion (V : Variation A.M r)
    {f : C.X → A.X} {g : C.X → B.X} (hf : C.M.RegularInCharts A.M f) (hg : C.M.RegularInCharts B.M g)
    (hd : DenseRange f) (hb : B.M.StableOverAlgebraics) (W : WeightedVariation B.M 0)
    {z : A.X} (D : V.MonodromySplit A.smooth z) {o : C.X}
    (h : (W.V.pullback hg).LoopInclusion (A := C) (D.moving.variation.pullback hf) o) :
    V.GenericMovingRealization (A := A) := by
  obtain ⟨R⟩ := hf.exists_multisection hd
  let P : SmoothPiece A (whole A.X) :=
    ⟨R.O, Subtype.val, R.incl, IsEmbedding.subtypeVal, R.U, R.isOpen, by
      change range (Subtype.val : R.U → A.X) = R.U ∩ univ
      rw [Subtype.range_val, inter_univ]⟩
  let u := cutMap R.image
  have hu : R.C.M.RegularInCharts R.O.M u := R.map
  obtain ⟨q, ⟨K⟩⟩ := hu.exists_directImageCharts R.cover (R.O.M.point R.w) R.finite
  have hs : Surjective u := fun x => ⟨K.center x (K.mark R.y), K.proj _ _ _⟩
  have ht (x : R.O.X) : (u ⁻¹' {x}).Finite := by
    refine (finite_range (K.center x)).subset ?_
    rintro v rfl
    exact ⟨K.mark v, K.center_mark v⟩
  obtain ⟨E⟩ := (V.pullback R.incl).exists_monodromySplit_smooth R.O.smooth R.w
  obtain ⟨F⟩ := V.exists_monodromySplit_smooth A.smooth (f R.z)
  have hF := F.loopInclusion_of_pullback (A := R.O) (B := A) (hf := R.incl) (z := R.w) E
  have hD := (F.loopInclusion_change (A := A) D).pullback (B := R.O) R.incl R.w
  have hi : (W.V.pullback (hg.comp R.regular)).LoopInclusion (A := R.C)
      (E.moving.variation.pullback hu) R.y :=
    (h.pullback R.regular R.y).trans ((hD.trans hF).pullback hu R.y)
  obtain ⟨T, hT⟩ := hi.loopMap
  exact ⟨P, ⟨⟨R.C, u, hu, R.cover, hs, ht, R.y, E, B, hb, W, g ∘ R.g, hg.comp R.regular, T, hT⟩⟩⟩

end Variation

namespace WeightedVariation

theorem genericRealization_of_nonmeagre_matches {w : ℤ} (V : WeightedVariation A.M w)
    (W : WeightedVariation B.M w) (hb : B.M.StableOverAlgebraics)
    (hn : ¬ IsMeagre (A.M.value ⁻¹' V.matchedPoints W)) :
    V.V.GenericMovingRealization (A := A) := by
  obtain ⟨L, f, g, hf, hg, hd, hm⟩ := (V.nonmeagre_matches_iff_correspondence W).mp hn
  obtain ⟨o, D, E, hi⟩ := V.loopInclusion_of_matching_correspondence W hf hg hd hm
  exact V.V.genericRealization_of_dominant_inclusion hf hg hd hb E.moving.weighted D hi

end WeightedVariation
end
end ZilberPink.Coordinates
