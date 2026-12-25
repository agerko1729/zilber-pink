import ZilberPink.BoundaryMatch.Denominators
import ZilberPink.PoleCurve.Parameter

/-!
# One boundary point for simultaneous Hecke matches
-/

/-!
## From simultaneous matches to all optimal subvarieties of a curve

On a full curve with moving coordinates, the points of excess orbit loss with
a CM coordinate form a finite set. It suffices to test ordinary triples and
disjoint pairs on the independent moving projections. No field of definition
is imposed on the curve.
-/

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Factors DisjointCusp TriangleCusp AffineLine ConjugateCount ModelObj IncidenceCount
open private one_class from ZilberPink.ModularCurves.Ordinary
noncomputable section

variable {k : ℕ} {Y : Subvariety (power k).X}

theorem finite_singular_complex (hd : sdim Y ≤ 1) {i : Fin k} (hi : ¬ ConstantSlot Y i) :
    {x ∈ DisjointCusp.below (TriangleCusp.joint k).V Y | invariant x i ∈ Andre.singular}.Finite := by
  obtain ⟨C, _, hb⟩ := CM.singular_height_subpower 1 zero_lt_one
  apply (finite_invariant_complex hd hi C 1).subset
  rintro x ⟨hx, hy⟩
  exact ⟨hx, by simpa only [polyHeight, Real.rpow_one, pow_one] using hb _ hy⟩

private theorem finite_cm_exceptions (hd : sdim Y ≤ 1) (hm : AllMoving Y) :
    {x ∈ DisjointCusp.below (TriangleCusp.joint k).V Y | ∃ i, invariant x i ∈ Andre.singular}.Finite :=
  (finite_iUnion fun i => finite_singular_complex hd (hm i)).subset
    (by rintro x ⟨hx, i, hi⟩; exact mem_iUnion.mpr ⟨i, hx, hi⟩)

theorem ordinary_triples_iff_complex {Y : Subvariety (power 3).X} (hd : sdim Y = 1)
    (hr : (TriangleCusp.joint 3).V.data.a Y = 3) (hm : AllMoving Y) :
    (optima (TriangleCusp.joint 3).V.data.e (inside (Y : Set (power 3).X))).Finite ↔
      (ordinaryTriples Y).Finite := by
  rw [curve_iff _ Y hd.le]
  refine ⟨fun h => h.subset (ordinaryTriples_subset hd.le hr), fun h => ?_⟩
  apply ((finite_cm_exceptions hd.le hm).union h).subset
  intro x hx
  let u := values (origin.slot line 3) x
  by_cases he : ∃ l, invariant x l ∈ Andre.singular
  · exact .inl ⟨hx, he⟩
  push Not at he
  have ho (i) : u i ∉ exceptional := fun hi =>
    he i (Andre.singular_eq.symm ▸ mem_image_of_mem jInvariant hi)
  have hu := hx.2
  rw [Variation.source_defect_sdim, hr, hd, rank_ordinary] at hu
  change ((parameterClasses u).ncard : ℤ) < 3 - 1 at hu
  exact .inr ⟨hx.1, he, fun i j => (matched_iff x i j).mp (one_class (u := u) (by omega) (ho i) (ho j))⟩

private theorem pairs_below {Y : Subvariety (power 4).X} (hd : sdim Y ≤ 1)
    (hr : (TriangleCusp.joint 4).V.data.a Y = 4) :
    coincidences Y ⊆ DisjointCusp.below (TriangleCusp.joint 4).V Y := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  rw [Variation.source_defect_sdim, hr, rank_ordinary]
  have hh := hx.2.rank
  omega

theorem ordinary_pairs_iff_complex {Y : Subvariety (power 4).X} (hd : sdim Y ≤ 1)
    (hr : (TriangleCusp.joint 4).V.data.a Y = 4) (hm : AllMoving Y) :
    (coincidences Y).Finite ↔ (ordinaryPairs Y).Finite := by
  refine ⟨fun h => h.subset fun _ hh => hh.1, fun h => ?_⟩
  apply ((finite_cm_exceptions hd hm).union h).subset
  intro x hx
  by_cases he : ∃ l, invariant x l ∈ Andre.singular
  · exact .inl ⟨pairs_below hd hr hx, he⟩
  exact .inr ⟨hx, fun l hl => he ⟨l, hl⟩⟩

/-- On a complex modular triple only full, moving curves require a test.
The conclusion concerns all optima, including those with CM coordinates. -/
theorem finite_triple_of_ordinary {Y : Subvariety (power 3).X} (hd : sdim Y ≤ 1)
    (h : sdim Y = 1 → (TriangleCusp.joint 3).V.data.a Y = 3 → AllMoving Y →
      (ordinaryTriples Y).Finite) :
    (optima (TriangleCusp.joint 3).V.data.e (inside (Y : Set (power 3).X))).Finite := by
  by_cases hd' : sdim Y = 1
  swap
  · exact finite_of_dim_lt_one _ (by omega)
  by_cases hr : (TriangleCusp.joint 3).V.data.a Y = 3
  swap
  · have hr' : (TriangleCusp.joint 3).V.data.a Y ≤ 3 :=
      ((TriangleCusp.joint 3).V.domain_mono (le_whole Y)).trans_eq (standard_power_domain origin 3)
    exact (ordinary_decomposition 3).finite_optima_of_domain_le_two
      (origin.slot_regular line 3) (by omega)
  by_cases hm : AllMoving Y
  · exact (ordinary_triples_iff_complex hd' hr hm).mpr (h hd' hr hm)
  by_cases ha : Chow.DefinedOverAlgebraics (power 3).M.chow (Y : Set (power 3).X)
  · exact FixedSlots.finite_three hd ha hr hm
  exact cube_finite_nonarithmetic Y ha

theorem finite_pairs_of_ordinary {Y : Subvariety (power 4).X} (hd : sdim Y ≤ 1)
    (hr : (TriangleCusp.joint 4).V.data.a Y = 4)
    (h : sdim Y = 1 → AllMoving Y → (ordinaryPairs Y).Finite) :
    (coincidences Y).Finite := by
  by_cases hd' : sdim Y = 1
  swap
  · exact ((curve_iff (TriangleCusp.joint 4).V Y hd).mp (finite_of_dim_lt_one _ (by omega))).subset
      (pairs_below hd hr)
  by_cases hm : AllMoving Y
  · exact (ordinary_pairs_iff_complex hd hr hm).mpr (h hd' hm)
  by_cases ha : Chow.DefinedOverAlgebraics (power 4).M.chow (Y : Set (power 4).X)
  · exact FixedSlots.finite_pairs hd ha hr hm
  exact finite_pairs_nonarithmetic hd hr ha

variable {S : ModelObj} {I : Type} {f : I → S.X → Space twice} {D : Subvariety S.X}

/-- Only independent moving triples and disjoint pairs on curves of dimension
one are needed, even when the source has repeated or constant slots. -/
theorem finite_curve_of_ordinary_projections [Finite I] {W : WeightedVariation S.M 1}
    (P : Parameters W (values f)) (hf : ∀ i, S.M.RegularInCharts line.M (f i))
    (hd : sdim D ≤ 1)
    (h₃ : ∀ e : Fin 3 → I, let C := (select_regular hf e).imageClosure D
      sdim C = 1 → (TriangleCusp.joint 3).V.data.a C = 3 → AllMoving C → (ordinaryTriples C).Finite)
    (h₄ : ∀ e : Fin 4 → I, let C := (select_regular hf e).imageClosure D
      sdim C = 1 → (TriangleCusp.joint 4).V.data.a C = 4 → AllMoving C → (ordinaryPairs C).Finite) :
    (optima W.V.data.e (inside (D : Set S.X))).Finite := by
  apply finite_curve_of_tests P hf hd
  · intro e C _
    exact finite_triple_of_ordinary (((select_regular hf e).sdim_imageClosure_le D).trans hd) (h₃ e)
  intro e C hr
  exact finite_pairs_of_ordinary (((select_regular hf e).sdim_imageClosure_le D).trans hd) hr
    (fun he => h₄ e he hr)

end
end ZilberPink.Legendre.ModularValuation

/-! ## Finite places for two simultaneous matches -/

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Factors DisjointCusp TriangleCusp ConjugateCount ModelObj IncidenceCount
open Precision.LineApprox CM.PoleLimits
noncomputable section
variable {k : ℕ} {Y : Subvariety (power k).X} {i j u v : Fin k}

/-- Away from the places where the second pair can have denominators,
the finite partner of the pole must be integral. -/
def BadPlacesCovered (a b c : ℂ) : Prop :=
  ∀ V : ValuationSubring ℂ, a ∉ V → b ∉ V ∨ c ∉ V

theorem BadPlacesCovered.of_integral {a b c : ℂ} (ha : IsIntegral ℤ a) :
    BadPlacesCovered a b c := by
  intro V hn
  have : IsIntegrallyClosedIn V.toSubring ℂ := inferInstanceAs (IsIntegrallyClosedIn V ℂ)
  exact (hn (mem_of_integral V.toSubring ha)).elim

/-- Fiber equations at a pole, with separation at the infinite places and
coverage of denominators at the finite places. -/
def AuxiliaryLimits (Y : Subvariety (power k).X) (i j u v : Fin k) : Prop :=
  ∃ (t : (power k).X → ℂ) (Z H F G : Fiber),
    (∀ w, {x ∈ (Y : Set (power k).X) | t x = w}.Finite) ∧
    (∀ a, Z.a a = 0) ∧ (∀ a, IsAlgebraic ℚ (H.a a)) ∧
    (∀ a, IsAlgebraic ℚ (F.a a)) ∧ (∀ b, IsAlgebraic ℚ (G.a b)) ∧
    (∀ a b c, BadPlacesCovered (H.a a) (F.a b) (G.a c)) ∧
    (∀ a b, CM.Disk.LimitPair (F.a a) (G.a b)) ∧
    ∀ x ∈ (Y : Set (power k).X), invariant x i ≠ 0 →
      Z.On (t x) (invariant x i)⁻¹ ∧ H.On (t x) (invariant x j) ∧
      F.On (t x) (invariant x u) ∧ G.On (t x) (invariant x v)

/-- Exclude small correspondences before bounding the denominator of
the parameter. Each excluded correspondence cuts out finitely many points. -/
theorem AuxiliaryLimits.finite (h : AuxiliaryLimits Y i j u v) (hd : sdim Y ≤ 1)
    (hi : ¬ConstantSlot Y i) (huv : u ≠ v) (hr : (TriangleCusp.joint k).V.data.a Y = k) :
    {x ∈ matchedLoss Y i j | relatedJ (invariant x u) (invariant x v)}.Finite := by
  obtain ⟨t, Z, H, F, G, hf, hZ, hH, hF, hG, hc, hsep, he⟩ := h
  obtain ⟨D, E, hD, hden⟩ := Fiber.denominator_pairs Z H F G hZ hH hF hG (fun V a b c => hc a b c V)
  let S := {x ∈ matchedLoss Y i j | relatedJ (invariant x u) (invariant x v)}
  let R := {x ∈ (Y : Set (power k).X) | ∃ n, 0 < n ∧ n ≤ E ∧
    CM.Correspondence n (invariant x u) (invariant x v)}
  have hR : R.Finite := bounded_matches hd huv hr E
  have hS : (S \ R).Finite := by
    refine finite_of_auxiliary_denominator hd hi huv hr (fun _ hx => hx.1.1.1) (fun _ hx => hx.1.2)
      t hf hZ hF hG hsep ?_ hD ?_
    · intro x hx hn
      obtain ⟨a, _, b, c⟩ := he x hx.1.1.1.1 hn
      exact ⟨a, b, c⟩
    intro x hx hn
    obtain ⟨a, b, c, d⟩ := he x hx.1.1.1.1 hn
    exact hden hn a b c d hx.1.1.2 hx.1.2 fun n hp hl hm => hx.2 ⟨hx.1.1.1.1, n, hp, hl, hm⟩
  exact (hR.union hS).subset (fun x hx => (em (x ∈ R)).imp_right (fun h => ⟨hx, h⟩))

end
end ZilberPink.Legendre.ModularValuation

/-!
## One boundary point of an arithmetic modular curve

One invariant diverges. The finite limits satisfy the two tests above.
On a curve over the algebraic numbers, we pass to a smooth
open where the first invariant is invertible. The omitted points are
finite, so the limiting filter lifts to the open. The auxiliary
parameter can then be extended by zero across the omitted points.
-/

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Factors DisjointCusp TriangleCusp ModelObj IncidenceCount Filter Function
open CM.PoleLimits CM.Node.HeckeTarget
open scoped Topology
noncomputable section

variable {k : ℕ} {Y : Subvariety (power k).X} {i j u v : Fin k}

/-- No condition is imposed on any other branch over the pole. -/
def BoundaryPoint (Y : Subvariety (power k).X) (i j u v : Fin k) : Prop :=
  ∃ (l : Filter (power k).X) (a b c : ℂ), l.NeBot ∧ (∀ᶠ x in l, x ∈ (Y : Set (power k).X)) ∧
    Tendsto (fun x => ‖invariant x i‖) l atTop ∧ Tendsto (fun x => invariant x j) l (𝓝 a) ∧
    Tendsto (fun x => invariant x u) l (𝓝 b) ∧ Tendsto (fun x => invariant x v) l (𝓝 c) ∧
    BadPlacesCovered a b c ∧ CM.Disk.LimitPair b c

theorem BoundaryPoint.of_sequence {p : ℕ → (power k).X} {a b c : ℂ}
    (hp : ∀ n, p n ∈ (Y : Set (power k).X))
    (hi : Tendsto (fun n => ‖invariant (p n) i‖) atTop atTop)
    (hj : Tendsto (fun n => invariant (p n) j) atTop (𝓝 a))
    (hu : Tendsto (fun n => invariant (p n) u) atTop (𝓝 b))
    (hv : Tendsto (fun n => invariant (p n) v) atTop (𝓝 c))
    (ha : BadPlacesCovered a b c) (hbc : CM.Disk.LimitPair b c) : BoundaryPoint Y i j u v := by
  refine ⟨map p atTop, a, b, c, inferInstance, ?_, ?_, ?_, ?_, ?_, ha, hbc⟩
  · exact eventually_map.mpr (.of_forall hp)
  · exact tendsto_map'_iff.mpr hi
  · exact tendsto_map'_iff.mpr hj
  · exact tendsto_map'_iff.mpr hu
  · exact tendsto_map'_iff.mpr hv

theorem BoundaryPoint.moving (h : BoundaryPoint Y i j u v) : ¬ ConstantSlot Y i := by
  obtain ⟨l, _, _, _, hl, hY, hp, _⟩ := h
  letI := hl
  rintro ⟨w, hw⟩
  obtain ⟨x, hx, hx'⟩ := (hY.and (hp.eventually (eventually_gt_atTop ‖w‖))).exists
  exact (ne_of_gt hx') (congrArg norm (hw x hx))

private abbrev OpenCurve (Y : Subvariety (power k).X) :=
  Spread.OpenModel (power k) (DisjointCusp.stable k) Y

private theorem finite_omitted (T : OpenCurve Y) (hd : sdim Y ≤ 1) :
    ((Y : Set (power k).X) ∩ T.Uᶜ).Finite := by
  apply (power k).M.finite_proper_curve hd (Y.isClosed.inter T.isOpen.isClosed_compl) inter_subset_left
  obtain ⟨x, hx, hy⟩ := T.nonempty
  exact fun h => (h hy).2 hx

private theorem eventually_open (T : OpenCurve Y) (hd : sdim Y ≤ 1)
    {l : Filter (power k).X} (hY : ∀ᶠ x in l, x ∈ (Y : Set (power k).X))
    (hi : Tendsto (fun x => ‖invariant x i‖) l atTop) :
    ∀ᶠ x in l, x ∈ T.U ∩ (Y : Set (power k).X) := by
  obtain ⟨C, hC⟩ := ((finite_omitted T hd).image (fun x => ‖invariant x i‖)).bddAbove
  filter_upwards [hY, hi.eventually (eventually_gt_atTop C)] with x hx hc
  exact ⟨by_contra (fun h => hc.not_ge (hC ⟨x, ⟨hx, h⟩, rfl⟩)), hx⟩

private theorem open_at_pole (hd : sdim Y ≤ 1)
    (ha : Chow.DefinedOverAlgebraics (power k).M.chow (Y : Set (power k).X))
    {l : Filter (power k).X} [l.NeBot] (hY : ∀ᶠ x in l, x ∈ (Y : Set (power k).X))
    (hi : Tendsto (fun x => ‖invariant x i‖) l atTop) :
    ∃ T : OpenCurve Y, (comap T.val l).NeBot ∧ ∀ x, invariant (T.val x) i ≠ 0 := by
  let hB := DisjointCusp.stable k
  let L : OpenCurve Y := ((hB.envelope_eq_iff Y).mpr ha) ▸ envelopeModel hB Y
  let U := L.U ∩ {x | invariant x i ≠ 0}
  have ho : IsOpen U := L.isOpen.inter (closed_js (origin.slot_regular line k) 0).isOpen_compl
  have hU : ∀ᶠ x in l, x ∈ U ∩ (Y : Set (power k).X) := by
    filter_upwards [eventually_open L hd hY hi, hi.eventually (eventually_gt_atTop 0)] with x hx hp
    exact ⟨⟨hx.1, norm_pos_iff.mp hp⟩, hx.2⟩
  have hh (σ : ArithmeticAut) : MapsTo (hB.act σ) (U ∩ (Y : Set (power k).X)) (U ∩ (Y : Set (power k).X)) := by
    rintro x ⟨⟨hx, hn⟩, hy⟩
    obtain ⟨hx', hy'⟩ := L.invariant σ ⟨hx, hy⟩
    refine ⟨⟨hx', ?_⟩, hy'⟩
    change invariant (hB.act σ x) i ≠ 0
    rw [invariant_act]
    exact (map_ne_zero σ).mpr hn
  let T : OpenCurve Y := ⟨U, ho, hU.exists, hh, fun _ h => L.good ⟨h.1.1, h.2⟩⟩
  refine ⟨T, comap_neBot_iff_frequently.mpr ?_, fun x => x.property.1.2⟩
  exact hU.frequently.mono fun x hx => ⟨⟨x, hx⟩, rfl⟩

private theorem extend_parameter (T : OpenCurve Y) (hd : sdim Y ≤ 1) (s : T.obj.X → ℂ)
    (hs : ∀ w, {x | s x = w}.Finite) :
    ∃ t : (power k).X → ℂ, (∀ w, {x ∈ (Y : Set (power k).X) | t x = w}.Finite) ∧
      ∀ x ∈ (Y : Set (power k).X), t x = 0 ∨ ∃ y, T.val y = x ∧ t x = s y := by
  classical
  let t := fun x => if h : x ∈ T.U ∩ (Y : Set (power k).X) then s ⟨x, h⟩ else 0
  refine ⟨t, fun w => ?_, fun x hx => ?_⟩
  · apply ((finite_omitted T hd).union ((hs w).image T.val)).subset
    rintro x ⟨hx, hw⟩
    by_cases h : x ∈ T.U
    · have he : x ∈ T.U ∩ (Y : Set (power k).X) := ⟨h, hx⟩
      exact .inr ⟨⟨x, he⟩, by simpa only [t, dif_pos he] using hw, rfl⟩
    exact .inl ⟨hx, h⟩
  by_cases h : x ∈ T.U ∩ (Y : Set (power k).X)
  · exact .inr ⟨⟨x, h⟩, rfl, dif_pos h⟩
  exact .inl (dif_neg h)

/-- At a pole on a curve over the algebraic numbers, finite limits are
algebraic. One parameter works simultaneously for all three limits. -/
theorem parameter_at_pole (hd : sdim Y ≤ 1)
    (ha : Chow.DefinedOverAlgebraics (power k).M.chow (Y : Set (power k).X))
    {l : Filter (power k).X} [l.NeBot] (hY : ∀ᶠ x in l, x ∈ (Y : Set (power k).X))
    {a b c : ℂ} (hi : Tendsto (fun x => ‖invariant x i‖) l atTop)
    (hj : Tendsto (fun x => invariant x j) l (𝓝 a))
    (hu : Tendsto (fun x => invariant x u) l (𝓝 b)) (hv : Tendsto (fun x => invariant x v) l (𝓝 c)) :
    IsAlgebraic ℚ a ∧ IsAlgebraic ℚ b ∧ IsAlgebraic ℚ c ∧
    ∃ (t : (power k).X → ℂ) (Z H F G : Fiber),
      (∀ w, {x ∈ (Y : Set (power k).X) | t x = w}.Finite) ∧
      (∀ r, Z.a r = 0) ∧ (∀ r, H.a r = a) ∧ (∀ r, F.a r = b) ∧ (∀ r, G.a r = c) ∧
      ∀ x ∈ (Y : Set (power k).X), Z.On (t x) (invariant x i)⁻¹ ∧ H.On (t x) (invariant x j) ∧
        F.On (t x) (invariant x u) ∧ G.On (t x) (invariant x v) := by
  obtain ⟨T, hl', h₀⟩ := open_at_pole hd ha hY hi
  let l' := comap T.val l
  have : l'.NeBot := hl'
  let f (r : Fin k) (x : T.obj.X) := invariant (T.val x) r
  let s := fun x => (f i x)⁻¹
  have hf (r : Fin k) : Scalar T.stable (f r) := by
    have hr : Scalar (DisjointCusp.stable k) (fun x => invariant x r) :=
      ⟨regular_jMap.comp (origin.slot_regular line k r), fun σ x => invariant_act σ x r⟩
    exact hr.restrict T
  have hs : Scalar T.stable s := (hf i).inv h₀
  have hne : ∀ x, s x ≠ 0 := fun x => inv_ne_zero (h₀ x)
  have hd' : sdim (whole T.obj.X) ≤ 1 := T.dimension.le.trans hd
  have ht : Tendsto T.val l' l := tendsto_comap
  have hs' : Tendsto s l' (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [s, f, norm_inv, Function.comp_def] using tendsto_inv_atTop_zero.comp (hi.comp ht)
  have hj' : Tendsto (f j) l' (𝓝 a) := hj.comp ht
  have hu' : Tendsto (f u) l' (𝓝 b) := hu.comp ht
  have hv' : Tendsto (f v) l' (𝓝 c) := hv.comp ht
  have ha' := hs.limit_alg (hf j) hd' hne hs' hj'
  have hb := hs.limit_alg (hf u) hd' hne hs' hu'
  have hc := hs.limit_alg (hf v) hd' hne hs' hv'
  let a' : Coeff := ⟨a, mem_algebraicClosure_iff.mpr ha'⟩
  let b' : Coeff := ⟨b, mem_algebraicClosure_iff.mpr hb⟩
  let c' : Coeff := ⟨c, mem_algebraicClosure_iff.mpr hc⟩
  obtain ⟨p, Z, H, F, G, hp, hZ, hH, hF, hG, he⟩ :=
    CM.PoleLimits.exists_parameter hd' hs (hf j) (hf u) (hf v) hne (a := a') (b := b') (c := c') l' hs' hj' hu' hv'
  obtain ⟨t, ht', ht''⟩ := extend_parameter T hd p hp
  refine ⟨ha', hb, hc, t, Z, H, F, G, ht', hZ, hH, hF, hG, fun x hx => ?_⟩
  rcases ht'' x hx with ht | ⟨y, rfl, ht⟩
  · simp only [ht, Fiber.On, ne_eq, not_true_eq_false, false_implies, and_self]
  rw [ht]
  exact he y

theorem BoundaryPoint.auxiliary (h : BoundaryPoint Y i j u v) (hd : sdim Y ≤ 1)
    (ha : Chow.DefinedOverAlgebraics (power k).M.chow (Y : Set (power k).X)) :
    AuxiliaryLimits Y i j u v := by
  obtain ⟨l, a, b, c, hl, hY, hi, hj, hu, hv, ha', hbc⟩ := h
  letI := hl
  obtain ⟨haa, hb, hc, t, Z, H, F, G, ht', hZ, hH, hF, hG, he⟩ :=
    parameter_at_pole hd ha hY hi hj hu hv
  refine ⟨t, Z, H, F, G, ht', hZ, fun r => ?_, fun r => ?_, fun r => ?_,
    fun r s t => ?_, fun r t => ?_, fun x hx _ => ?_⟩
  · rw [hH r]; exact haa
  · rw [hF r]; exact hb
  · rw [hG r]; exact hc
  · rw [hH r, hF s, hG t]; exact ha'
  · rw [hF r, hG t]; exact hbc
  exact he x hx

end
end ZilberPink.Legendre.ModularValuation

/-!
## Finiteness from one boundary point

For triples the conclusion concerns all optima over the complex numbers.
For four independent factors one boundary point controls the specified
pairing. To treat a curve in a larger system, test each independent
moving projection separately.
-/

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Factors DisjointCusp TriangleCusp AffineLine ConjugateCount ModelObj IncidenceCount
noncomputable section

theorem BoundaryPoint.finite_triple {Y : Subvariety (power 3).X} {i j u v : Fin 3}
    (h : BoundaryPoint Y i j u v) (hd : sdim Y ≤ 1) (huv : u ≠ v) :
    (optima (TriangleCusp.joint 3).V.data.e (inside (Y : Set (power 3).X))).Finite := by
  by_cases ha : Chow.DefinedOverAlgebraics (power 3).M.chow (Y : Set (power 3).X)
  swap
  · exact cube_finite_nonarithmetic Y ha
  apply finite_triple_of_ordinary hd
  intro _ hr _
  apply ((h.auxiliary hd ha).finite hd h.moving huv hr).subset
  exact fun x hx => ⟨⟨ordinaryTriples_subset hd hr hx, hx.2.2 i j⟩, hx.2.2 u v⟩

open Filter
open scoped Topology

/-- In a triple the finite partner can be chosen from the second pair.
There is then no integrality condition on either limit. -/
theorem finite_triple_of_one_pole {Y : Subvariety (power 3).X} {i u v : Fin 3}
    (hd : sdim Y ≤ 1) (huv : u ≠ v) {l : Filter (power 3).X} [l.NeBot]
    (hY : ∀ᶠ x in l, x ∈ (Y : Set (power 3).X))
    {b c : ℂ} (hi : Tendsto (fun x => ‖invariant x i‖) l atTop)
    (hu : Tendsto (fun x => invariant x u) l (𝓝 b)) (hv : Tendsto (fun x => invariant x v) l (𝓝 c))
    (hbc : CM.Disk.LimitPair b c) :
    (optima (TriangleCusp.joint 3).V.data.e (inside (Y : Set (power 3).X))).Finite := by
  have h : BoundaryPoint Y i u u v :=
    ⟨l, b, b, c, inferInstance, hY, hi, hu, hu, hv, fun _ h => Or.inl h, hbc⟩
  exact h.finite_triple hd huv

/-- Each of the four positions can supply the pole for the indicated pairing. -/
def PairBoundary (Y : Subvariety (power 4).X) : Prop :=
  BoundaryPoint Y 0 1 2 3 ∨ BoundaryPoint Y 1 0 2 3 ∨
  BoundaryPoint Y 2 3 0 1 ∨ BoundaryPoint Y 3 2 0 1

private theorem reverse_match {x y : ℂ} (h : relatedJ x y) : relatedJ y x := by
  obtain ⟨n, hn, he⟩ := h
  exact ⟨n, hn, CM.Node.correspondence_symm hn he⟩

theorem PairBoundary.finite {Y : Subvariety (power 4).X} (h : PairBoundary Y)
    (hd : sdim Y ≤ 1) (hr : (TriangleCusp.joint 4).V.data.a Y = 4) :
    (coincidences Y).Finite := by
  by_cases ha : Chow.DefinedOverAlgebraics (power 4).M.chow (Y : Set (power 4).X)
  swap
  · exact finite_pairs_nonarithmetic hd hr ha
  have aux {i j u v : Fin 4} (hp : BoundaryPoint Y i j u v) (huv : u ≠ v)
      (he : ∀ w : Fin 4 → ℂ, relatedJ (w 0) (w 1) → relatedJ (w 2) (w 3) →
        relatedJ (w i) (w j) ∧ relatedJ (w u) (w v)) : (coincidences Y).Finite := by
    apply ((hp.auxiliary hd ha).finite hd hp.moving huv hr).subset
    rintro x ⟨hx, hm⟩
    obtain ⟨h₁, h₂⟩ := he (invariant x) ((matched_iff x 0 1).mp hm.1) ((matched_iff x 2 3).mp hm.2)
    refine ⟨⟨⟨hx, ?_⟩, h₁⟩, h₂⟩
    rw [Variation.source_defect_sdim, hr, rank_ordinary]
    have := hm.rank
    omega
  rcases h with h | h | h | h
  · exact aux h (by decide) (fun _ a b => ⟨a, b⟩)
  · exact aux h (by decide) (fun _ a b => ⟨reverse_match a, b⟩)
  · exact aux h (by decide) (fun _ a b => ⟨b, a⟩)
  exact aux h (by decide) (fun _ a b => ⟨reverse_match b, a⟩)

/-- Only moving, arithmetic image curves of full orbit dimension
need testing. Choose a boundary point or a height bound for a
matched pair, separately on each projected curve. -/
structure CurveTests {S : ModelObj} {I : Type} {f : I → S.X → Space twice}
    (hf : ∀ i, S.M.RegularInCharts line.M (f i))
    (D : Subvariety S.X) : Prop where
  triples : ∀ e : Fin 3 → I, let C := (select_regular hf e).imageClosure D
    sdim C = 1 → (TriangleCusp.joint 3).V.data.a C = 3 → AllMoving C →
    Chow.DefinedOverAlgebraics (power 3).M.chow (C : Set (power 3).X) →
      (∃ i j u v, u ≠ v ∧ BoundaryPoint C i j u v) ∨
        ∃ i j, i ≠ j ∧ MatchedHeight (pairValues C i j)
  pairs : ∀ e : Fin 4 → I, let C := (select_regular hf e).imageClosure D
    sdim C = 1 → (TriangleCusp.joint 4).V.data.a C = 4 → AllMoving C →
    Chow.DefinedOverAlgebraics (power 4).M.chow (C : Set (power 4).X) →
      PairBoundary C ∨ MatchedHeight (pairValues C 0 1) ∨ MatchedHeight (pairValues C 2 3)

/-- Each projection is tested independently. There is
no test for nonarithmetic, dependent or constant-slot projections. -/
theorem finite_curve_of_criteria {S : ModelObj} {I : Type} [Finite I]
    {W : WeightedVariation S.M 1} {f : I → S.X → Space twice} {D : Subvariety S.X}
    (P : Parameters W (values f)) (hf : ∀ i, S.M.RegularInCharts line.M (f i)) (hd : sdim D ≤ 1)
    (h : CurveTests hf D) :
    (optima W.V.data.e (inside (D : Set S.X))).Finite := by
  apply finite_curve_of_ordinary_projections P hf hd
  · intro e C hc hr hm
    apply (ordinary_triples_iff_complex hc hr hm).mp
    by_cases ha : Chow.DefinedOverAlgebraics (power 3).M.chow (C : Set (power 3).X)
    · rcases h.triples e hc hr hm ha with ⟨_, _, _, _, huv, h⟩ | ⟨i, j, hij, ht⟩
      · exact h.finite_triple hc.le huv
      exact finite_triple_of_one_test hc.le ha hr hm hij (.inl (finite_match_of_height hc.le ha hr hm hij ht))
    exact cube_finite_nonarithmetic C ha
  intro e C hc hr hm
  apply (ordinary_pairs_iff_complex hc.le hr hm).mp
  by_cases ha : Chow.DefinedOverAlgebraics (power 4).M.chow (C : Set (power 4).X)
  · rcases h.pairs e hc hr hm ha with hb | ht
    · exact hb.finite hc.le hr
    exact finite_pairs_of_test hc.le ha hr hm (ht.imp
      (fun h => .inl (finite_match_of_height hc.le ha hr hm (by decide) h))
      (fun h => .inl (finite_match_of_height hc.le ha hr hm (by decide) h)))
  exact finite_pairs_nonarithmetic hc.le hr ha

end
end ZilberPink.Legendre.ModularValuation
