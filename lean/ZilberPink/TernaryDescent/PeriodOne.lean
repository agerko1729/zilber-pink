import ZilberPink.TernaryDescent.Frozen

/-!
# Finiteness outside the arithmetic members

On a smooth base stable over the algebraic numbers, assume rational
ternary monodromy ideals and period dimension at most one. Only
finitely many atypical subvarieties fail to descend. Fixed parts are
unrestricted. For the actual period image we require properness.
-/

/-!
## Descent of a special subvariety with constant period

Equality modulo actual monodromy lets us transport both fibers of the moving
system along paths with identical Hodge tori. Freezing the moving system at
an algebraic representative bounds the period dimension of the arithmetic
envelope by zero.
-/

namespace ZilberPink.Coordinates.Variation

open Set HodgeSum
noncomputable section
variable {A : ModelObj} {r : ℕ} {V : Variation A.M r} {z x y : A.X}

private theorem paths_of_actual
    (h : V.chosenPeriodMap (z := z) le_rfl x = V.chosenPeriodMap (z := z) le_rfl y) :
    ∃ (γ : Path (A.M.point x) (A.M.point z)) (δ : Path (A.M.point y) (A.M.point z)),
      ∀ t, torusOperator V.weight V.label (V.transportedFrame γ).val t =
        torusOperator V.weight V.label (V.transportedFrame δ).val t := by
  letI := A.M.pathConnected_points
  let γ := PathConnectedSpace.somePath (A.M.point x) (A.M.point z)
  let δ := PathConnectedSpace.somePath (A.M.point y) (A.M.point z)
  rw [V.chosenPeriodMap_eq_class le_rfl γ, V.chosenPeriodMap_eq_class le_rfl δ,
    flagClass_eq_iff] at h
  obtain ⟨_, ⟨η, rfl⟩, he⟩ := h
  have hf (p) : step V.label (V.transportedFrame (γ.trans η)).val p =
      step V.label (V.transportedFrame δ).val p := by
    rw [V.step_transportedFrame, V.transportChange_trans, RationalChange.comp_image,
      ← V.step_transportedFrame γ, ← he]
  have hp := (V.polarized_transportedFrame (γ.trans η)).piece_eq_of_step_eq
    (V.polarized_transportedFrame δ) hf
  exact ⟨γ.trans η, δ, torusOperator_eq_of_pieces_eq _ _ _ _ _
    (V.transportedFrame (γ.trans η)).property (V.transportedFrame δ).property hp⟩

private theorem actual_of_paths (hw : V.weight = 0)
    (γ : Path (A.M.point x) (A.M.point z)) (δ : Path (A.M.point y) (A.M.point z))
    (h : ∀ t, t ≠ 0 → torusOperator V.weight V.label (V.transportedFrame γ).val t =
      torusOperator V.weight V.label (V.transportedFrame δ).val t) :
    V.chosenPeriodMap (z := z) le_rfl x = V.chosenPeriodMap (z := z) le_rfl y := by
  rw [V.chosenPeriodMap_eq_class le_rfl γ, V.chosenPeriodMap_eq_class le_rfl δ, flagClass_eq_iff]
  refine ⟨1, (V.monodromyGroup z).one_mem, fun p => ?_⟩
  symm
  apply RationalChange.step_image _ (V.transportedFrame γ).property (V.transportedFrame δ).property
  intro q
  change (1 : Mat r).mulVec '' _ = _
  simp only [Matrix.one_mulVec, image_id']
  ext v
  rw [weightZero_piece_iff (V.transportedFrame γ).property,
    weightZero_piece_iff (V.transportedFrame δ).property]
  rw [hw] at h
  exact forall_congr' fun t => forall_congr' fun ht => by rw [h t ht]

private theorem transported_freeze (U : Variation A.M r) (c : A.X)
    (γ : Path (A.M.point x) (A.M.point z)) (t : ℂ) :
    torusOperator (U.frozenPair c).weight (U.frozenPair c).label
      ((U.frozenPair c).transportedFrame γ).val t =
      block (torusOperator U.weight U.label (U.H c c) t)
        (torusOperator U.weight U.label (U.transportedFrame γ).val t) := by
  let f := A.M.regular_const A.M c
  let C := U.pullback f
  have hb : (C.transportedFrame γ).val = U.H c c := by
    have he : f.onPath γ = Path.refl (A.M.point c) := by apply Path.ext; rfl
    change (C.transportChange γ).l * U.H c c = _
    rw [U.pullback_transportChange f, he, U.transportChange_refl_l, one_mul]
  change torusOperator U.weight (Fin.append U.label U.label) ((C.directSum U rfl).transportedFrame γ).val t = _
  rw [C.directSum_transportedFrame, torus_block _ _ _ (C.transportedFrame γ).property
    (U.transportedFrame γ).property, hb]

namespace MonodromySplit

variable (D : V.MonodromySplit A.smooth z)

theorem frozen_moving_of_actual (c : A.X)
    (he : V.chosenPeriodMap (z := z) le_rfl x = V.chosenPeriodMap (z := z) le_rfl y) :
    (D.moving.variation.frozenPair c).chosenPeriodMap (z := z) le_rfl x =
      (D.moving.variation.frozenPair c).chosenPeriodMap (z := z) le_rfl y := by
  obtain ⟨γ, δ, h⟩ := paths_of_actual he
  apply actual_of_paths rfl γ δ
  intro t ht
  rw [transported_freeze, transported_freeze]
  apply congrArg
  have hγ := Subsystem.end_transported_torus (V.based A.smooth z) γ D.moving ht
  have hδ := Subsystem.end_transported_torus (V.based A.smooth z) δ D.moving ht
  rw [based_transportedFrame] at hγ hδ
  change _ = EndHodge.action (torusOperator V.weight V.label _ t) * D.E.A at hγ hδ
  rw [h t] at hγ
  have hh := congrArg (fun T => D.E.L * T) (hγ.trans hδ.symm)
  simpa only [← Matrix.mul_assoc, D.E.LA, Matrix.one_mul] using hh

/-- A special subvariety with constant period descends when its actual period
has an algebraic representative and the moving square has arithmetic specials.
There is no restriction on the fixed part or the ambient period dimension. -/
theorem special_descent_zero {Z : Subvariety A.X} (ha : A.M.StableOverAlgebraics)
    (hs : PairDrop.SquareSpecials (B := A) D.moving.weighted)
    (hp : V.data.p Z = 0) (hz : Z ∈ V.data.special)
    (hx : x ∈ (Z : Set A.X)) (hy : A.M.AlgebraicPoint y)
    (he : V.chosenPeriodMap (z := z) le_rfl x = V.chosenPeriodMap (z := z) le_rfl y) :
    Chow.DefinedOverAlgebraics A.M.chow (Z : Set A.X) := by
  let U := D.moving.variation
  let W := U.frozenPair y
  let C := U.pullback (A.M.regular_const A.M y)
  have hw : W.ArithmeticSpecials (B := A) := by
    apply PairDrop.pair_arithmetic D.moving.weighted ha ha hs
      (U := D.moving.weighted.freeze y) (V := D.moving.weighted)
    · exact ⟨_, A.M.regular_const A.M y, fun σ _ => (ha.act_of_algebraicPoint σ hy).symm, rfl⟩
    · exact ⟨_, A.M.regular_id, fun _ _ => rfl, rfl⟩
  obtain ⟨u, hu, hr⟩ := (W.domain_isGreatest Z).1
  have hu' := V.chosenPeriodMap_constant_on (z := z) le_rfl A.smooth hp hu hx
  have hZ : W.data.a Z = U.pointOrbitRank y :=
    hr.symm.trans ((W.pointOrbitRank_eq_of_chosen le_rfl
      (D.frozen_moving_of_actual y (hu'.trans he))).trans (U.frozenPair_point y))
  let E := ha.envelope Z
  have hC : C.data.a E = U.pointOrbitRank y := by
    obtain ⟨v, _, hv⟩ := (C.domain_isGreatest E).1
    exact hv.symm.trans (U.pullback_pointOrbitRank _ v)
  have hE : V.data.p E = 0 := by
    have hrep : W.LocalHodgeRepresentation C := (C.directSum_quotient_left U rfl).representation
    have hl := hrep.period_add_orbit_le_of_zero A.smooth (ShortPower.period_freeze D.moving.weighted y E)
    have hwP : W.data.p = V.data.p :=
      (ShortPower.period_frozenPair D.moving.weighted y).trans D.moving_period
    rw [hwP, hC, hw.domain_envelope ha Z, hZ] at hl
    have hn : 0 ≤ V.data.p E := Int.natCast_nonneg _
    omega
  apply (ha.envelope_eq_iff Z).mp
  by_contra h
  exact hz _ (lt_of_le_of_ne (ha.le_envelope Z) (Ne.symm h))
    (V.group_eq_of_period_zero_smooth A.smooth hE (ha.le_envelope Z)).symm

theorem special_descent_one {Z : Subvariety A.X} (ha : A.M.StableOverAlgebraics)
    (hs : PairDrop.SquareSpecials (B := A) D.moving.weighted)
    (hp : V.data.p (whole A.X) = 1) (hz : Z ∈ V.data.special) (hne : Z ≠ whole A.X)
    (hx : x ∈ (Z : Set A.X)) (hy : A.M.AlgebraicPoint y)
    (he : V.chosenPeriodMap (z := z) le_rfl x = V.chosenPeriodMap (z := z) le_rfl y) :
    Chow.DefinedOverAlgebraics A.M.chow (Z : Set A.X) := by
  exact D.special_descent_zero ha hs (V.period_zero_of_proper_special_one A.smooth hp hz hne) hz hx hy he

end MonodromySplit
end
end ZilberPink.Coordinates.Variation

/-!
## Nonarithmetic atypical members in period dimension at most one

The base can have arbitrary dimension. Count entire special
subvarieties. A subvariety defined over the algebraic numbers
can have many points with transcendental coordinates.
-/

namespace ZilberPink.Coordinates.BKU
open Set SpinProduct
noncomputable section
variable {A : ModelObj} {r : ℕ} (V : Variation A.M r) {z : A.X} {Γ : Subgroup (RationalChange r)}
    (hg : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel A.smooth z Γ)
    (hd : V.data.p (whole A.X) ≤ 1) (ha : A.M.StableOverAlgebraics)
    (hV : HasTernaryIdeals (B := A) V)

include hl hd ha hV in
/-- Only finitely many exceptional period values lack an algebraic
representative. This applies also at the exact monodromy group. -/
theorem finite_unrepresented_periods :
    (V.chosenPeriodMap hg '' V.exceptionalPoints \
      V.chosenPeriodMap hg '' {x | A.M.AlgebraicPoint x}).Finite := by
  let F := V.chosenPeriodMap hg
  obtain ⟨G, hG⟩ := ha.exists_surjective_curve A.smooth
  have hc : sdim (whole G.C.X) = 1 := by simp only [sdim, ←G.proj.smooth.eq_height, Nat.cast_one]
  have ht := Variation.finite_ternary_transcendental hc hG.proj.stable (hV.pullback (B := G.C) G.regular)
  refine ((V.finite_missing_chosen A.smooth hg hl hd G).union (ht.image (F ∘ G.f))).subset ?_
  rintro _ ⟨⟨x, hx, rfl⟩, hn⟩
  by_cases h : F x ∈ range (F ∘ G.f)
  · obtain ⟨y, hy⟩ := h
    have hr : y ∈ (V.pullback G.regular).exceptionalPoints := by
      rw [V.exceptionalPoints_surjectiveCurve A.smooth G hd]
      change V.pointOrbitRank (G.f y) + 2 ≤ _
      rw [V.pointOrbitRank_eq_of_chosen hg hy]
      exact hx
    refine Or.inr ⟨y, ⟨?_, fun hy' => hn ⟨G.f y, hG.algebraic_image hy', hy⟩⟩, hy⟩
    rw [Variation.highOrbitLoss, Variation.domain_point]
    exact hr
  exact Or.inl ⟨mem_range_self _, h⟩

include hl hd in
/-- Each proper special member has constant period and is an
irreducible component of the closed fiber at that period. -/
private theorem finite_over_values {T : Set (FlagQuotient V.label Γ)} (hT : T.Finite) :
    {Y ∈ V.data.special | Y ≠ whole A.X ∧ ∃ x ∈ (Y : Set A.X), V.chosenPeriodMap hg x ∈ T}.Finite := by
  letI := A.M.noetherian
  have hc := V.isClosed_domain_fiber_one A.smooth hg hl hd
  refine (hT.biUnion fun b _ => finite_maximalMembers_inside (hc b)).subset ?_
  rintro Y ⟨hY, hn, x, hx, ht⟩
  have h := V.period_lt_of_special_smooth A.smooth hY hn
  have hk : 0 ≤ V.data.p Y := Int.natCast_nonneg _
  have he : V.data.p Y = 0 := by omega
  exact mem_iUnion₂.mpr ⟨_, ht, V.special_in_chosen_fiber hg A.smooth (hc _) ⟨hY,
    fun _ hy => V.chosenPeriodMap_constant_on hg A.smooth he hy hx⟩⟩

include hd ha hV in
/-- For numerical members use exact monodromy to descend the
components of fibers that have an algebraic representative. -/
theorem finite_nonarithmetic_numerical_one :
    {Z ∈ V.data.numerical | ¬ Chow.DefinedOverAlgebraics A.M.chow (Z : Set A.X)}.Finite := by
  obtain ⟨z, D, hD⟩ := hV
  have hmoving := full_moving hD
  have hs : PairDrop.SquareSpecials (B := A) D.moving.weighted :=
    (hmoving.external hmoving rfl).arithmetic (A.M.stableOverAlgebraics_segre A.M ha ha)
  let hm := V.monodromy_domainLevel A.smooth z
  have he := finite_unrepresented_periods V le_rfl hm hd ha ⟨z, D, hD⟩
  refine (finite_over_values V le_rfl hm hd he).subset ?_
  rintro Z ⟨hZ, hn⟩
  have hne : Z ≠ whole A.X := by rintro rfl; exact hn A.M.definedOverAlgebraics_univ
  obtain ⟨x, hx⟩ := Z.isIrreducible.nonempty
  have ht := V.period_lt_of_special_smooth A.smooth hZ.1 hne
  have hk : 0 ≤ V.data.p Z := Int.natCast_nonneg _
  have hp : V.data.p (whole A.X) = 1 := by omega
  have he : x ∈ V.exceptionalPoints := by
    rw [Variation.exceptionalPoints, ←V.locus_numerical_period_one A.smooth hp]
    exact mem_iUnion₂.mpr ⟨Z, hZ, hx⟩
  refine ⟨hZ.1, hne, x, hx, ⟨x, he, rfl⟩, ?_⟩
  rintro ⟨y, hy, he⟩
  exact hn (D.special_descent_one ha hs hp hZ.1 hne hx hy he.symm)

include hl hd ha hV in
/-- Count singular period values at the chosen level. Their
singularity need not be preserved by a change of level. -/
theorem finite_nonarithmetic_period_one_analytic :
    {Z ∈ V.atypicalByDimension hg | ¬ Chow.DefinedOverAlgebraics A.M.chow (Z : Set A.X)}.Finite := by
  rw [V.atypicalByDimension_eq A.smooth hg hl, Variation.chosenCombined, V.chosenImageNumerical_eq,
    V.imageNumerical_eq_smooth A.smooth, V.pathSpecial_eq_smooth A.smooth]
  have h := finite_over_values V hg hl hd (V.finite_hodgeSingular_one A.smooth hg hl hd)
  refine ((finite_nonarithmetic_numerical_one V hd ha hV).union h).subset ?_
  rintro Z ⟨hn | ⟨hs, hm⟩, hz⟩
  · exact Or.inl ⟨hn, hz⟩
  obtain ⟨x, hx⟩ := Z.isIrreducible.nonempty
  exact Or.inr ⟨hs, fun he => hz (he.symm ▸ A.M.definedOverAlgebraics_univ), x, hx, hm ⟨x, hx, rfl⟩⟩

include hl hd ha hV in
/-- At any domain level containing monodromy with a proper period
map, only finitely many atypical members fail to descend. -/
theorem finite_nonarithmetic_period_one (hp : IsProperMap (V.hodgePeriodMap hg A.smooth)) :
    {Z ∈ atypical V hg | ¬ Chow.DefinedOverAlgebraics A.M.chow (Z : Set A.X)}.Finite := by
  rw [atypical_eq V hg A.smooth hl hp, V.atypicalBySheaf_eq A.smooth hg hl]
  exact finite_nonarithmetic_period_one_analytic V hg hl hd ha hV

end
end ZilberPink.Coordinates.BKU
