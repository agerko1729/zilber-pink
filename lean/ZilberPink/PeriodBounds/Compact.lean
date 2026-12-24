import ZilberPink.PeriodBounds.Exclusion

/-! # Changing the marking of a curve of projectors -/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set Matrix EndHodge GradeProjection
noncomputable section

variable {B C : ModelObj} {r : ℕ} {V : Variation B.M r} {i x y : B.X}

/-- Any exact-rank grading certificate in the chosen marking works, provided
its projector lies in the given family. No denominator bound is needed.
The point Lie algebra normalizes the certificate space, so adjoining it
adds no directions modulo the flag stabilizer. -/
theorem Represents.of_cert {D : Set (Mat (r*r))} {hy : y ∈ V.patch i}
    {R : Submodule ℂ (Mat r)} (P : GradingProjector.Projector (form (V.Q i)) (subspace R))
    (hr : RationalSpace R) (hc : GradingLie.Closed R) (hg : grade V.weight V.label (V.H i y) ∈ R)
    (hk : Filtered.rank (parabolicSpace V.label (V.H i y)) R ≤ V.pointOrbitRank y)
    (hp : P.val ∈ D) : Represents V i D y := by
  refine ⟨hy, P.val, hp, P.mul_eq P, ?_⟩
  rw [fixedSpace_eq P]
  refine ⟨hg, ?_⟩
  let F := parabolicSpace V.label (V.H i y)
  have hb := (V.polarized i y hy).basis
  have hle : V.chartLieSpace hy ≤ R ⊔ F :=
    le_sup_of_normalizes hb hg hc (GradingLie.normalizes hb hr hc hg)
  have hh := Filtered.rank_sup_le F R F
  rw [show Filtered.rank F F = 0 by rw [Filtered.rank, inf_idem, sub_self], add_zero] at hh
  exact (Filtered.rank_mono F (sup_le le_sup_left hle)).trans (hh.trans hk)

theorem Represents.of_projector {D : Set (Mat (r*r))} {hy : y ∈ V.patch i}
    (P : GradingProjector.Projector (form (V.Q i)) (subspace (V.chartLieSpace hy)))
    (hp : P.val ∈ D) : Represents V i D y := by
  refine ⟨hy, P.val, hp, P.mul_eq P, ?_⟩
  rw [fixedSpace_eq P, sup_idem, V.chart_orbitRank hy]
  exact ⟨grade_mem_lie _ _ _ (V.polarized i y hy).basis, le_rfl⟩

private theorem fixed_transport (E : RationalChange r) (P : Mat (r*r)) :
    (fixedSpace P).map (sandwich E.l E.v) = fixedSpace (E.endChange.act P) := by
  let J := E.endChange
  have he (X : Mat r) : pack (E.act X) = J.l.mulVec (pack X) := by
    change pack (E.l * X * E.v) = (pair E.l E.l⁻¹).mulVec (pack X)
    rw [← pack_unpack ((pair E.l E.l⁻¹).mulVec _), unpack_mulVec, unpack_pack, inv_eq_right_inv E.lv]
  have hf (X : Mat r) : E.act X ∈ fixedSpace (J.act P) ↔ X ∈ fixedSpace P := by
    rw [mem_fixedSpace, mem_fixedSpace, he]
    change (J.l * P * J.v).mulVec _ = _ ↔ _
    rw [mulVec_mulVec, mul_assoc, J.vl, mul_one, ← mulVec_mulVec]
    exact ⟨fun h => by simpa only [mulVec_mulVec, ← mul_assoc, J.vl, one_mul, one_mulVec] using congrArg J.v.mulVec h,
      congrArg J.l.mulVec⟩
  apply le_antisymm
  · rintro _ ⟨X, hX, rfl⟩
    exact (hf X).mpr hX
  intro X hX
  refine ⟨E.reverse.act X, (hf _).mp ?_, E.act_reverse X⟩
  rwa [E.act_reverse]

/-- Transport witnesses by the transition at the given point. -/
theorem Represents.transport {D D' : Set (Mat (r*r))} (h : Represents V i D y)
    (hy : y ∈ V.patch x)
    (hm : ∀ hi : y ∈ V.patch i, MapsTo (V.transition hy hi).endChange.act D D') :
    Represents V x D' y := by
  obtain ⟨hi, P, hp, hu, hg, hk⟩ := h
  let E := V.transition hy hi
  let J := E.endChange
  have hs := V.transition_step hy hi
  have ha := V.polarized i y hi
  have hb := V.polarized x y hy
  have he := E.piece_image_of_step ha hb hs
  refine ⟨hy, J.act P, hm hi hp, by rw [← J.act_mul, hu], ?_⟩
  rw [← fixed_transport E]
  refine ⟨⟨_, hg, E.act_grade V.weight ha.basis hb.basis he⟩, ?_⟩
  have hL : V.chartLieSpace hy ≤ (V.chartLieSpace hi).map (sandwich E.l E.v) := by
    intro X hX
    exact ⟨E.reverse.act X, E.reverse.maps_lie (E.reverse.maps_group (fun p => E.reverse_image (he p))) hX,
      E.act_reverse X⟩
  refine (Filtered.rank_mono _ (sup_le_sup_left hL _)).trans ?_
  rw [← Submodule.map_sup]
  apply le_trans _ hk
  apply le_of_eq
  apply Filtered.rank_map_of_iff
  intro X _
  change E.act X ∈ parabolic V.label (V.H x y) ↔ X ∈ parabolic V.label (V.H i y)
  refine ⟨fun hX => ?_, fun hX => E.maps_parabolic hs hX⟩
  simpa using E.reverse.maps_parabolic (fun p => E.reverse_image (hs p)) hX

/-- The point certificate supplies a witness in any overlapping marking
with the same clearing denominator. A common family containing these
witnesses is a separate condition. -/
theorem Represents.exists_of_cert {N : ℕ} (hy : y ∈ V.patch i)
    (h : GradingProjector.Cert V y N (V.pointOrbitRank y)) :
    ∃ (P : Mat (r*r)) (d : ℤ), d ≠ 0 ∧ d.natAbs ≤ N ∧ FixedSpan.Integral ((d : ℂ) • P) ∧
      ∀ D : Set (Mat (r*r)), P ∈ D → Represents V i D y := by
  obtain ⟨R, P, hr, hc, hg, hk, d, hd, hn, hp⟩ := h
  let E := (V.transition hy (V.covers y)).endChange
  have hE : E.integral := RationalChange.endChange_integral (V.transition_integral _ _)
  refine ⟨E.act P.val, d, hd, hn, GradingProjector.integral_conjugate hE hp, fun D hD => ?_⟩
  have he : Represents V y {P.val} y := Represents.of_cert (hy := V.covers y) P hr hc hg hk rfl
  exact he.transport hy (fun _ => mapsTo_singleton.mpr hD)

/-- The overlap transition is locally constant. Conjugating the whole family
by that single transition preserves regularity and the orbit-rank condition. -/
theorem remarking (hx : x ∈ V.patch i) {A : C.X → Mat (r*r)} {Y : Subvariety C.X}
    (hY : sdim Y ≤ 1) (hA : RegularMatrix C A) :
    ∃ D : Set (Mat (r*r)), CurveParameters D ∧
      B.M.Near x (fun y => Represents V i (A '' (Y : Set C.X)) y → Represents V x D y) := by
  let E := V.transition (V.covers x) hx
  let J := E.endChange
  have hr : RegularMatrix C (fun t => J.act (A t)) :=
    ((RegularMatrix.const C J.l).mul hA).mul (RegularMatrix.const C J.v)
  refine ⟨_, CurveParameters.of_sdim hY hr, ?_⟩
  have h := (V.openPatch _ _ (V.covers x)).and (V.locallyConstant _ _ _ (V.covers x) hx)
  refine h.mono ?_
  rintro y ⟨hy, he⟩ hP
  refine hP.transport hy ?_
  rintro hi _ ⟨t, ht, rfl⟩
  have hE : V.transition hy hi = E :=
    RationalChange.eq_of_left_eq (congrArg (fun T => T.map (Int.castRingHom ℂ)) he)
  rw [hE]
  exact mem_image_of_mem _ ht

end
end ZilberPink.Coordinates.HorizontalDimension

/-!
## Optimal points represented by a curve of matrices

Compactness is in the classical topology of the source. The parameter
curve and its image need not be compact.
-/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set
open scoped Topology
noncomputable section

variable {B C : ModelObj} {r : ℕ} {V : Variation B.M r} {i : B.X}
  {Y : Subvariety B.X} {T : Subvariety C.X} {K : Set B.M.Points}

/-- In one marking on a compact set, a fixed algebraic curve of witnesses
represents only finitely many optimal points. -/
theorem compact_optimal_points
    (hK : IsCompact K) (hi : ∀ x ∈ K, B.M.value x ∈ V.patch i)
    {A : C.X → Mat (r*r)} (hT : sdim T ≤ 1) (hA : RegularMatrix C A) :
    {y | B.M.point y ∈ K ∧ point y ∈ optima V.data.e (inside (Y : Set B.X)) ∧
      Represents V i (A '' (T : Set C.X)) y}.Finite := by
  let U (x : B.M.Points) := {z | point (B.M.value z) ∈ optima V.data.e (inside (Y : Set B.X)) →
    Represents V i (A '' (T : Set C.X)) (B.M.value z) → B.M.value z = B.M.value x}
  have hu : ∀ x ∈ K, U x ∈ 𝓝 x := by
    intro x hx
    obtain ⟨D, hD, he⟩ := remarking (hi x hx) hT hA
    exact (B.M.eventually_point_iff (B.M.value x) (· ∈ U x)).mpr
      ((he.and (local_finite (V := V) (Y := Y) (B.M.value x) hD)).mono fun _ hz ho hr => hz.2 ho (hz.1 hr))
  obtain ⟨F, _, hf⟩ := hK.elim_nhds_subcover U hu
  refine (F.finite_toSet.image B.M.value).subset ?_
  rintro y ⟨hy, ho, hr⟩
  obtain ⟨x, hx, he⟩ := mem_iUnion₂.mp (hf hy)
  exact ⟨x, hx, (he ho hr).symm⟩

/-- Specialization to the isolated drops in the source-defect criterion. -/
theorem compact_maximalDropsIn
    (hK : IsCompact K) (hi : ∀ x ∈ K, B.M.value x ∈ V.patch i)
    {A : C.X → Mat (r*r)} (hT : sdim T ≤ 1) (hA : RegularMatrix C A) :
    {y | B.M.point y ∈ K ∧ y ∈ V.maximalDropsIn Y ∧ Represents V i (A '' (T : Set C.X)) y}.Finite :=
  (compact_optimal_points (V := V) (Y := Y) hK hi hT hA).subset fun _ hy =>
    ⟨hy.1, V.maximalDropsIn_optimal hy.2.1, hy.2.2⟩

end
end ZilberPink.Coordinates.HorizontalDimension
