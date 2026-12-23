import ZilberPink.BKUFieldLineSum
import ZilberPink.RationalCurves.Ideals
import ZilberPink.BKUFieldPositiveFull

/-!
# Arithmetic patches for direct sums and monodromy ideals
-/

/-!
## Arithmetic patches on the moving adjoint

A rational Hodge quotient of equal rank transports a comparison.
The de Rham connection stays unchanged. Its filtration frame only
requires a permutation of columns. Orthogonality for the Killing
form gives equality of ranks for the sum of the simple ideals.

Constructing integral subsystems requires that monodromy preserve
each ideal. Neat monodromy suffices for this condition.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open Fuchsian Matrix Filter Set Module WeightedVariation
open scoped Topology
noncomputable section

variable {r s m : ℕ} {a b : Fin r → ℤ} {T H K : Mat r}

/-- An invertible Hodge map gives a matching of the labels by a
nonzero term in the determinant expansion. -/
private theorem match_labels (h : WeightZeroMap T a H b K)
    (ht : T.det ≠ 0) (hh : H.det ≠ 0) (hk : K.det ≠ 0) :
    ∃ e : Equiv.Perm (Fin r), ∀ i, a (e i) = b i := by
  let C := K⁻¹ * T * H
  have hc : C.det ≠ 0 := by
    rw [show C = K⁻¹ * T * H from rfl, det_mul, det_mul]
    exact mul_ne_zero (mul_ne_zero (K.isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr hk)).ne_zero ht) hh
  have he (i j) (hne : b i ≠ a j) : C i j = 0 := by
    obtain ⟨u, hu, hv⟩ := h.maps_piece hh hk _ (column_in_piece a H j)
    have he := congrArg (fun w => K⁻¹.mulVec w i) hv
    simp only [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hk), one_mulVec] at he
    exact he.symm.trans (hu i hne)
  have hex : ∃ e : Equiv.Perm (Fin r), ∀ j, b (e j) = a j := by
    by_contra! h
    apply hc
    rw [det_apply]
    refine Finset.sum_eq_zero fun e _ => ?_
    obtain ⟨j, hj⟩ := h e
    rw [Finset.prod_eq_zero (f := fun i => C (e i) i) (Finset.mem_univ j) (he (e j) j hj), smul_zero]
  obtain ⟨e, he⟩ := hex
  exact ⟨e.symm, fun i => by rw [← he, e.apply_symm_apply]⟩

variable {B : ModelObj} {x z : B.X} {V : Variation B.M r} {W : Variation B.M s}
    {L : B.M.ImmersedPlot (whole B.X) x m}

theorem centered_quotient (h : V.LocalHodgeQuotient W) (x : B.X) :
    ∃ P, B.M.Near x (V.ChartQuotient W x x P) := by
  obtain ⟨i, j, P, hP⟩ := h.2 x
  have hv := V.near_chartQuotient_transition hP.self.1 (V.covers x)
  have hw := W.near_chartQuotient_transition (W.covers x) hP.self.2.1
  refine ⟨(MTQuotient.ofChange (W.transition (W.covers x) hP.self.2.1)).comp
    (P.comp (MTQuotient.ofChange (V.transition hP.self.1 (V.covers x)))), ?_⟩
  refine ((hv.and hP).and hw).mono fun y hy => ?_
  have ht := hy.2.2.2
  rw [← h.1] at ht
  exact ⟨hy.1.1.1, hy.2.2.1, ht.comp (hy.1.2.2.2.comp hy.1.1.2.2)⟩

theorem patch_of_comparison {W : Variation B.M r} {P : MTQuotient r r}
    (hP : B.M.Near x (V.ChartQuotient W x x P)) (hw : V.weight = 0) (D : V.ArithmeticPatch L) :
    ∃ E : W.ArithmeticPatch L, E.i = x ∧ ∀ t, E.c t = D.remark.c t * P.sectionMap := by
  let i := x
  let j := x
  let T : RationalChange r :=
    ⟨P.q, P.sectionMap, P.right_inv, mul_eq_one_comm.mp P.right_inv,
      fun a b => rational_of_fixed fun σ => congrFun (congrFun (P.rational_q σ) a) b,
      fun a b => rational_of_fixed fun σ => congrFun (congrFun (P.rational_section σ) a) b⟩
  have he (y : B.X) (hy : V.ChartQuotient W i j P y) :
      WeightZeroMap T.l V.label (V.H i y) W.label (W.H j y) := by
    have hh := hy.2.2
    rwa [hw] at hh
  have hx := hP.self
  obtain ⟨e, he'⟩ := match_labels (he x hx) T.det_left_ne_zero
    (V.polarized i x hx.1).basis (W.polarized j x hx.2.1).basis
  let A := D.remark
  let S := fun t => (T.l * A.S t).submatrix id e
  let c := fun t => A.c t * T.v
  have hS (u v) : AnalyticAt ℂ (fun t => S t u v) 0 :=
    analytic_mul_frame (A := fun _ => T.l) (fun _ _ => analyticAt_const) A.frame.analytic u (e v)
  have hf : HorizontalFrame W.label (W.H j ∘ L.g) S := by
    refine W.horizontalFrame_of_flags L.plot (L.center.symm ▸ hx.2.1) hS ?_
    have hn : B.M.Near (L.g 0) (V.ChartQuotient W i j P) := L.center.symm ▸ hP
    filter_upwards [A.frame.flags, L.plot.eventually_of_near hn] with t ht hy
    have hd : (S t).det ≠ 0 := by
      rw [show S t = (T.l * A.S t).submatrix id e from rfl, det_permute', det_mul]
      exact mul_ne_zero (Int.cast_ne_zero.mpr (Equiv.Perm.sign e).ne_zero) (mul_ne_zero T.det_left_ne_zero ht.1)
    have hV := (V.polarized i _ hy.1).basis
    have hW := (W.polarized j _ hy.2.1).basis
    refine ⟨hd, steps_of_columns hW hd fun k => ?_⟩
    change T.l.mulVec (fun j => A.S t j (e k)) ∈ step W.label (W.H j (L.g t)) (W.label k)
    apply (he _ hy).maps_step hV hW
    rw [← he' k, ← show step V.label (A.S t) (V.label (e k)) = step V.label (V.H i (L.g t)) _ from ht.2 _]
    exact column_mem_step V.label (A.S t) (e k)
  let G := A.deRham.remark A.analytic T
  have hc (u v) : AnalyticAt ℂ (fun t => c t u v) 0 :=
    analytic_mul_frame (B := fun _ => T.v) A.analytic (fun _ _ => analyticAt_const) u v
  have hn : (c 0).det ≠ 0 := by
    rw [show c 0 = A.c 0 * T.v from rfl, det_mul]
    exact mul_ne_zero A.invertible (det_ne_zero_of_left_inverse T.lv)
  let H : BaseDeRham (B.M.chart L.j ∘ L.g) c S :=
    ⟨G.Γ, fun u v => G.flagRegular u (e v), G.connectionRegular, G.horizontal⟩
  let E : W.ArithmeticPatch L := ⟨j, hx.2.1, S, hf, c, hc, hn, H⟩
  exact ⟨E, rfl, fun _ => rfl⟩

theorem patch_of_isomorphism (h : V.LocalHodgeQuotient W) (hr : r = s) (hw : V.weight = 0)
    (D : V.ArithmeticPatch L) : ∃ E : W.ArithmeticPatch L, E.i = x := by
  subst s
  obtain ⟨P, hP⟩ := centered_quotient (B := B) h x
  obtain ⟨E, hi, _⟩ := patch_of_comparison hP hw D
  exact ⟨E, hi⟩

private theorem orthogonal_dimension {n : ℕ} (U : Fin n → Submodule ℂ (Vec r))
    (h : ⨆ i, U i = ⊤) {b : LinearMap.BilinForm ℂ (Vec r)} (hn : b.Nondegenerate)
    (ho : ∀ i j, i ≠ j → ∀ v ∈ U i, ∀ w ∈ U j, b v w = 0) :
    ∑ i, finrank ℂ (U i) = r := by
  have hi : iSupIndep U := by
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv hs i hi
    apply hn.1 (v i)
    have hj (j) (w) (hw : w ∈ U j) : b (v i) w = 0 := by
      by_cases he : i = j
      swap
      · exact ho i j he _ (hv i hi) w hw
      subst j
      have hf : (∑ j ∈ s, b (v j) w) = 0 := by
        rw [← LinearMap.sum_apply, ← map_sum, hs, map_zero, LinearMap.zero_apply]
      rwa [Finset.sum_eq_single i (fun j hj hji => ho j i hji _ (hv j hj) w hw)
        (fun h' => (h' hi).elim)] at hf
    intro w
    refine Submodule.iSup_induction (motive := fun w => b (v i) w = 0) U (show w ∈ ⨆ i, U i by rw [h]; trivial)
      hj (map_zero _) (fun _ _ h₁ h₂ => by simpa only [map_add, add_zero] using congrArg₂ (· + ·) h₁ h₂)
  have hd := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hi h
  have he := (LinearEquiv.ofBijective (DirectSum.coeLinearMap U) hd).finrank_eq
  simpa only [finrank_directSum, finrank_pi, Fintype.card_fin] using he

open Fuchsian.SpinSquare.Dimension

theorem moving_sum_of_ideals (D : V.MonodromySplit B.smooth z) (h : TernaryIdeals (A := B) D)
    (hi : ∀ J : LieIdeal ℂ (D.movingLie ℂ), IsAtom J →
      ∀ g ∈ D.moving.variation.monodromyGroup z, MapsTo g.l.mulVec (D.idealCoordinates J) (D.idealCoordinates J)) :
    ∃ l : List (WeightedVariation B.M 0), (∀ T ∈ l, T.r = 3 ∧ 0 < T.V.data.p (whole B.X)) ∧
      (sum l).r = D.s ∧ (sum l).V.LocalHodgeQuotient D.moving.variation := by
  classical
  obtain ⟨n, J, hj, ht, ho⟩ := FrickeIdeal.ideal_decomposition D
  choose E hE hA using fun i => ideal_subsystem (S := B) D (J i) h (hj i) (hi (J i) (hj i))
  let A := fun i => Classical.choice (hA i)
  let l := (Finset.univ : Finset (Fin n)).toList.map (fun i => (A i).weighted)
  have he : (⨆ i, (E i).space) = ⊤ := by simpa only [hE] using ht
  have hq := Variation.Subsystem.spanning_quotient (S := B) A rfl he
  have hd := orthogonal_dimension _ ht (D.nondegenerate_killing ℂ) ho
  have hJ (i) : finrank ℂ (D.idealCoordinates (J i)) = 3 := (h _ (hj i)).1
  have hr : (sum l).r = D.s := by
    rw [rank_sum, show l.map WeightedVariation.r = (Finset.univ : Finset (Fin n)).toList.map (fun _ => 3) by
      simp only [l, List.map_map]; rfl]
    simpa [hJ] using hd
  refine ⟨l, fun T hT => ?_, hr, hq⟩
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hT
  refine ⟨rfl, ?_⟩
  by_contra! he
  have hp : (A i).variation.data.p (whole B.X) = 0 := le_antisymm he (Int.natCast_nonneg _)
  have hz := D.noMonodromyInvariants.noFixedSubsystem B.smooth _ _ (A i) hp
  contradiction

theorem sum_of_ideals (D : V.MonodromySplit B.smooth z) (h : TernaryIdeals (A := B) D)
    (hi : ∀ J : LieIdeal ℂ (D.movingLie ℂ), IsAtom J →
      ∀ g ∈ D.moving.variation.monodromyGroup z, MapsTo g.l.mulVec (D.idealCoordinates J) (D.idealCoordinates J)) :
    ∃ l : List (WeightedVariation B.M 0), (∀ T ∈ l, T.r = 3) ∧
      (sum l).r = D.s ∧ (sum l).V.LocalHodgeQuotient D.moving.variation := by
  obtain ⟨l, hT, hr, hq⟩ := moving_sum_of_ideals (B := B) D h hi
  exact ⟨l, fun T ht => (hT T ht).1, hr, hq⟩

theorem patch_of_ideals (D : V.MonodromySplit B.smooth z) (h : TernaryIdeals (A := B) D)
    (hi : ∀ J : LieIdeal ℂ (D.movingLie ℂ), IsAtom J →
      ∀ g ∈ D.moving.variation.monodromyGroup z, MapsTo g.l.mulVec (D.idealCoordinates J) (D.idealCoordinates J))
    (h₃ : ∀ W : Variation B.M 3, W.weight = 0 → Nonempty (W.ArithmeticPatch L)) :
    ∃ E : D.moving.variation.ArithmeticPatch L, E.i = x := by
  obtain ⟨l, hT, hr, hq⟩ := sum_of_ideals (B := B) D h hi
  obtain ⟨F, _⟩ := WeightedVariation.exists_patch_sum (L := L) l (fun T ht => by
    obtain ⟨r, U, hw⟩ := T
    have he : r = 3 := hT _ ht
    subst r
    exact h₃ U hw)
  exact patch_of_isomorphism (B := B) hq hr (sum l).weight F

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Projector transport in a centered arithmetic frame

A comparison whose ratio to every conjugate of the central
comparison normalizes the point Lie algebra transports the
projector to a constant vector fixed by every arithmetic
automorphism. The normalizer condition passes to Hodge
isomorphisms and independent direct sums.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open Fuchsian Matrix Filter Set Module WeightedVariation HodgeSum
open scoped Topology
noncomputable section

variable {r s m : ℕ} {B : ModelObj} {x z : B.X} {V : Variation B.M r} {W : Variation B.M s}
    {L : B.M.ImmersedPlot (whole B.X) x m}

/-- The marking of the patch is required separately to be the center. -/
def Normalizing (D : V.ArithmeticPatch L) : Prop :=
  ∀ᶠ t in 𝓝 0, ∀ σ : ArithmeticAut,
    (σ.toRingHom.mapMatrix (D.c 0))⁻¹ * D.c t ∈ normalizer (V.pointLieSpace x)

theorem remark_c_of_center {D : V.ArithmeticPatch L} (hi : D.i = x) (t : Vec m) :
    D.remark.c t = D.c t := by
  simp only [D.remark_c, hi, V.transition_self, show (1 : RationalChange r).v = 1 from rfl, mul_one]

theorem Normalizing.allConjugatesMatch {D : V.ArithmeticPatch L} (h : Normalizing (B := B) D)
    (hi : D.i = x) {hb : B.M.StableOverAlgebraics} (P : ProjectiveModel.FieldProjection hb L) :
    (D.projectorPatch (B := B)).AllConjugatesMatch P (V.gradingVector x) := by
  have he (t : Vec P.d) :
      (D.projectorPatch (B := B)).transported P (V.gradingVector x) t =
        (EndHodge.action (EndHodge.action (D.c (P.f t)))).mulVec (V.gradingVector x) := by
    change (EndHodge.action (EndHodge.action (D.remark.c (P.f t)))).mulVec _ = _
    rw [remark_c_of_center (B := B) hi]
  filter_upwards [P.tendsto.eventually h] with t ht σ _
  rw [he, he, P.origin]
  exact V.gradingVector_conjugate x σ D.invertible (ht σ)

private theorem normalizer_map {P : MTQuotient r r} {U : Submodule ℂ (Mat r)}
    {A : Mat r} (h : A ∈ normalizer U) : P.l A ∈ normalizer (U.map P.l) := by
  have hl : P.sectionMap * P.q = 1 := mul_eq_one_comm.mp P.right_inv
  have hm (C D : Mat r) : P.l C * P.l D = P.l (C * D) := by
    simp only [MTQuotient.l_apply, mul_assoc]
    rw [← mul_assoc P.sectionMap, hl, one_mul]
  have hi : P.l A * P.l A⁻¹ = 1 := by rw [hm, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.1), P.l_one]
  refine ⟨det_ne_zero_of_right_inverse hi, ?_⟩
  rintro _ ⟨T, ht, rfl⟩
  rw [inv_eq_right_inv hi, hm, hm]
  exact ⟨_, h.2 T ht, rfl⟩

/-- Transport is pointwise in the parameter. This also applies to
comparisons known to normalize only at the center. -/
theorem transfer_normalizer {D : V.ArithmeticPatch L} (hi : D.i = x)
    (hq : V.LocalHodgeQuotient W) (hr : r = s) (hw : V.weight = 0) :
    ∃ E : W.ArithmeticPatch L, E.i = x ∧ ∀ t (σ : ArithmeticAut),
      (σ.toRingHom.mapMatrix (D.c 0))⁻¹ * D.c t ∈ normalizer (V.pointLieSpace x) →
      (σ.toRingHom.mapMatrix (E.c 0))⁻¹ * E.c t ∈ normalizer (W.pointLieSpace x) := by
  subst s
  obtain ⟨P, hP⟩ := centered_quotient (B := B) hq x
  obtain ⟨E, hE, he⟩ := patch_of_comparison hP hw D
  refine ⟨E, hE, ?_⟩
  have hmap : (V.pointLieSpace x).map P.l = W.pointLieSpace x := (hP.self.projection hq.1).2.2.1
  intro t σ ht
  have hh : σ.toRingHom.mapMatrix P.sectionMap = P.sectionMap := P.rational_section σ.toRingEquiv
  have hc (t) : E.c t = D.c t * P.sectionMap := by rw [he, remark_c_of_center (B := B) hi]
  have hp : P.sectionMap⁻¹ = P.q := inv_eq_right_inv (mul_eq_one_comm.mp P.right_inv)
  have hz := normalizer_map (P := P) ht
  rw [hmap] at hz
  simpa only [hc, map_mul, hh, Matrix.mul_inv_rev, hp, MTQuotient.l_apply, mul_assoc] using hz

theorem Normalizing.isomorphism {D : V.ArithmeticPatch L} (h : Normalizing (B := B) D) (hi : D.i = x)
    (hq : V.LocalHodgeQuotient W) (hr : r = s) (hw : V.weight = 0) :
    ∃ E : W.ArithmeticPatch L, E.i = x ∧ Normalizing (B := B) E := by
  obtain ⟨E, he, ht⟩ := transfer_normalizer (B := B) hi hq hr hw
  exact ⟨E, he, h.mono fun t h σ => ht t σ (h σ)⟩

private def jointSpace (U : Submodule ℂ (Mat r)) (T : Submodule ℂ (Mat s)) : Submodule ℂ (Mat (r+s)) :=
  ((Transvection.blocks r s).comp (U.subtype.prodMap T.subtype)).range

private theorem joint_dimension (U : Submodule ℂ (Mat r)) (T : Submodule ℂ (Mat s)) :
    finrank ℂ (jointSpace U T) = finrank ℂ U + finrank ℂ T := by
  unfold jointSpace
  rw [LinearMap.finrank_range_of_inj, finrank_prod]
  intro a b h
  have he := Transvection.injective_blocks h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))

private theorem joint_le (hw : V.weight = W.weight) :
    (V.directSum W hw).pointLieSpace x ≤ jointSpace (V.pointLieSpace x) (W.pointLieSpace x) := by
  let Z := V.directSum W hw
  have h₁ : Z.ChartQuotient V x x (projLeft r s) x :=
    ⟨Z.covers x, V.covers x, V.directSum_compatible_left W hw (Z.covers x)⟩
  have h₂ : Z.ChartQuotient W x x (projRight r s) x :=
    ⟨Z.covers x, W.covers x, V.directSum_compatible_right W hw (Z.covers x)⟩
  intro A hA
  have hv : (projLeft r s).l A ∈ V.pointLieSpace x := by
    rw [← show (Z.pointLieSpace x).map _ = V.pointLieSpace x from (h₁.projection rfl).2.2.1]
    exact ⟨_, hA, rfl⟩
  have hw' : (projRight r s).l A ∈ W.pointLieSpace x := by
    rw [← show (Z.pointLieSpace x).map _ = W.pointLieSpace x from (h₂.projection hw).2.2.1]
    exact ⟨_, hA, rfl⟩
  exact ⟨(⟨_, hv⟩, ⟨_, hw'⟩), (V.directSum_lie_block W hw x hA).symm⟩

private theorem normalizer_block {U : Submodule ℂ (Mat r)} {T : Submodule ℂ (Mat s)}
    {A : Mat r} {C : Mat s} (ha : A ∈ normalizer U) (hc : C ∈ normalizer T) :
    block A C ∈ normalizer (jointSpace U T) := by
  refine ⟨by rw [block_det]; exact mul_ne_zero ha.1 hc.1, ?_⟩
  rintro _ ⟨⟨X, Y⟩, rfl⟩
  change block A C * block X.val Y.val * (block A C)⁻¹ ∈ _
  rw [block_inv ha.1 hc.1, block_mul, block_mul]
  exact ⟨(⟨_, ha.2 _ X.property⟩, ⟨_, hc.2 _ Y.property⟩), rfl⟩

theorem Normalizing.directSum {E : V.ArithmeticPatch L} {F : W.ArithmeticPatch L}
    (hE : Normalizing (B := B) E) (hF : Normalizing (B := B) F) (hw : V.weight = W.weight) (hi : E.i = F.i)
    (hd : finrank ℂ ((V.directSum W hw).pointLieSpace x) =
      finrank ℂ (V.pointLieSpace x) + finrank ℂ (W.pointLieSpace x)) :
    Normalizing (B := B) (E.directSum F hw hi) := by
  have h : (V.directSum W hw).pointLieSpace x = jointSpace (V.pointLieSpace x) (W.pointLieSpace x) :=
    Submodule.eq_of_le_of_finrank_eq (joint_le (B := B) hw) (hd.trans (joint_dimension _ _).symm)
  filter_upwards [hE, hF] with t ht ht' σ
  have he (M : Mat r) (N : Mat s) :
      σ.toRingHom.mapMatrix (block M N) = block (σ.toRingHom.mapMatrix M) (σ.toRingHom.mapMatrix N) :=
    block_map _ _ _
  have h₁ : (σ.toRingHom.mapMatrix (E.c 0)).det ≠ 0 := by rw [← RingHom.map_det, map_ne_zero]; exact E.invertible
  have h₂ : (σ.toRingHom.mapMatrix (F.c 0)).det ≠ 0 := by rw [← RingHom.map_det, map_ne_zero]; exact F.invertible
  change (σ.toRingHom.mapMatrix (block (E.c 0) (F.c 0)))⁻¹ * block (E.c t) (F.c t) ∈ _
  rw [h, he, block_inv h₁ h₂, block_mul]
  exact normalizer_block (ht σ) (ht' σ)

private theorem ternary_bound (V : Variation B.M 3) (hw : V.weight = 0) :
    finrank ℂ (V.pointLieSpace x) ≤ 3 := by
  have hb := V.polarized x x (V.covers x)
  rw [hw] at hb
  have he : V.pointLieSpace x = SpinSquare.Joint.L hb := by
    ext T
    change T ∈ lie (pointGroup V.weight _ _) ↔ T ∈ lie (pointGroup 0 _ _)
    rw [hw]
  rw [he]
  exact (Submodule.finrank_mono (SpinSquare.Joint.lie_skew hb)).trans (SpinSquare.Joint.skew_bound hb)

private theorem list_normalizing (l : List (WeightedVariation B.M 0)) (hr : ∀ T ∈ l, T.r = 3)
    (h₃ : ∀ W : Variation B.M 3, W.weight = 0 → finrank ℂ (W.pointLieSpace x) = 3 →
      ∃ D : W.ArithmeticPatch L, D.i = x ∧ Normalizing (B := B) D) :
    finrank ℂ ((sum l).V.pointLieSpace x) ≤ (sum l).r ∧
      ((sum l).r ≤ finrank ℂ ((sum l).V.pointLieSpace x) →
        ∃ D : (sum l).V.ArithmeticPatch L, D.i = x ∧ Normalizing (B := B) D) := by
  induction l with
  | nil =>
    let V : Variation B.M 0 := (empty B.M 0).V
    have hz : finrank ℂ (V.pointLieSpace x) = 0 := finrank_zero_of_subsingleton
    refine ⟨hz.le, fun _ => ?_⟩
    obtain ⟨D, hi⟩ := WeightedVariation.exists_patch_sum (k := 0) (L := L) [] (by simp)
    refine ⟨D, hi, .of_forall fun t σ => ?_⟩
    have he (T : Mat 0) : T ∈ normalizer (V.pointLieSpace x) := by
      rw [show T = 1 from Subsingleton.elim _ _]
      exact ⟨by simp, fun X hX => by simpa using hX⟩
    exact he _
  | cons U l ih =>
    obtain ⟨r, V, hv⟩ := U
    have hr' : r = 3 := hr _ (List.mem_cons_self ..)
    subst r
    let W := (sum l).V
    have hw : V.weight = W.weight := hv.trans (sum l).weight.symm
    obtain ⟨hw₁, hw₂⟩ := ih (fun T ht => hr T (List.mem_cons_of_mem _ ht))
    have hm := (Submodule.finrank_mono (joint_le (B := B) (x := x) hw)).trans_eq (joint_dimension _ _)
    have hv' := ternary_bound (B := B) (x := x) V hv
    refine ⟨hm.trans (Nat.add_le_add hv' hw₁), fun h => ?_⟩
    change 3 + (sum l).r ≤ finrank ℂ ((V.directSum W hw).pointLieSpace x) at h
    change finrank ℂ (W.pointLieSpace x) ≤ (sum l).r at hw₁
    obtain ⟨D, hd, hD⟩ := h₃ V hv (by omega)
    obtain ⟨E, he, hE⟩ := hw₂ (show (sum l).r ≤ finrank ℂ (W.pointLieSpace x) by omega)
    have hj : finrank ℂ ((V.directSum W hw).pointLieSpace x) =
        finrank ℂ (V.pointLieSpace x) + finrank ℂ (W.pointLieSpace x) := by omega
    exact ⟨D.directSum E hw (hd.trans he.symm), hd, hD.directSum hE hw _ hj⟩

open SpinSquare.Dimension

/-- At full orbit rank, the dimension of the moving point Lie algebra
is the rank of the moving adjoint. Hence all ternary blocks have
full Lie dimension and contribute independently. -/
theorem normalizing_of_ideals (D : V.MonodromySplit B.smooth z) (h : TernaryIdeals (A := B) D)
    (hi : ∀ J : LieIdeal ℂ (D.movingLie ℂ), IsAtom J →
      ∀ g ∈ D.moving.variation.monodromyGroup z, MapsTo g.l.mulVec (D.idealCoordinates J) (D.idealCoordinates J))
    (h₃ : ∀ W : Variation B.M 3, W.weight = 0 → finrank ℂ (W.pointLieSpace x) = 3 →
      ∃ E : W.ArithmeticPatch L, E.i = x ∧ Normalizing (B := B) E)
    (hx : D.moving.variation.pointOrbitRank x = D.moving.variation.data.a (whole B.X)) :
    ∃ E : D.moving.variation.ArithmeticPatch L, E.i = x ∧ Normalizing (B := B) E := by
  obtain ⟨l, hT, hr, hq⟩ := sum_of_ideals (B := B) D h hi
  obtain ⟨P, hP⟩ := centered_quotient (B := B) hq x
  have hm : ((sum l).V.pointLieSpace x).map P.l = D.moving.variation.pointLieSpace x :=
    (hP.self.projection hq.1).2.2.1
  have hd : (sum l).r ≤ finrank ℂ ((sum l).V.pointLieSpace x) := by
    calc
      _ = D.s := hr
      _ = finrank ℂ (D.moving.variation.pointLieSpace x) := by
        rw [D.fullLie.pointLieSpace_of_max hx]
        exact (D.moving_rank_at (A := B) x).symm
      _ ≤ _ := by rw [← hm]; exact Submodule.finrank_map_le _ _
  obtain ⟨E, he, he'⟩ := (list_normalizing (B := B) l hT h₃).2 hd
  exact he'.isomorphism he hq hr (sum l).weight

end
end ZilberPink.Coordinates.FlagJets.Recenter
