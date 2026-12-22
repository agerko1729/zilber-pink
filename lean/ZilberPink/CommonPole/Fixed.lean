import ZilberPink.PointBounds.ScalarHeight
import ZilberPink.ArithmeticProjectionStratum
import ZilberPink.CommonPole.Complex
import ZilberPink.BKUFrozenTriple
import ZilberPink.CommonPole.HeckeHeight

/-!
# Height of a single invariant along an arithmetic modular curve

Pass to a smooth arithmetic open of the curve. It misses only
finitely many points. The orbit dimension at the generic point
of the curve is exactly that of the restricted variation.
-/

namespace ZilberPink.ConjugateCount

open Set Coordinates Legendre.Factors Legendre.DisjointCusp AffineLine
noncomputable section
variable {B : ModelObj} {Y : Subvariety B.X} {Q : Finset ℂ} {g : B.X → Space Q}

theorem finite_scalar_below (hB : B.M.StableOverAlgebraics) (hd : sdim Y ≤ 1)
    (ha : Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X))
    {n : ℕ} {W : Fin n → Variation B.M 2} (h : ∀ i, (W i).IsElliptic)
    (hg : B.M.RegularInCharts (model Q) g) (hn : ¬∃ v, ∀ x ∈ (Y : Set B.X), coord (g x) = v)
    (hσ : ∀ σ x, coord (g (hB.act σ x)) = σ (coord (g x))) (H : ℝ) (k : ℕ) :
    {x ∈ below (ellipticSum h).V Y | polyHeight H k (coord (g x))}.Finite := by
  let V := (ellipticSum h).V
  by_cases hd' : sdim Y = 1
  swap
  · exact ((curve_iff V Y hd).mp (finite_of_dim_lt_one V (by omega))).subset (fun _ h => h.1)
  let T : Spread.OpenModel B hB Y := ((hB.envelope_eq_iff Y).mpr ha) ▸ envelopeModel hB Y
  let P := T.toSmoothPiece
  have hr : P.regular.imageClosure (whole P.B.X) = Y := by
    apply SetLike.coe_injective
    change closure (P.val '' univ) = _
    rw [image_univ,P.closure_range]
  have he : (V.pullback P.regular).data.a (whole P.B.X) = V.data.a Y := by
    rw [(V.pullback_ranks P.regular B.smooth _).2,hr]
  have hp : sdim (whole P.B.X) ≤ 1 := by
    rw [←P.regular.sdim_imageClosure_eq_of_injOn _ P.embedding.injective.injOn,hr]
    exact hd
  have hc : ((Y : Set B.X) ∩ P.Uᶜ).Finite := by
    apply B.M.finite_proper_curve hd (Y.isClosed.inter P.isOpen.isClosed_compl) inter_subset_left
    obtain ⟨x,hx,hy⟩ := P.nonempty
    exact fun h => (h hy).2 hx
  have hn' : ¬∃ v, ∀ x, coord ((g ∘ P.val) x) = v := by
    rintro ⟨v,hv⟩
    obtain ⟨x⟩ := (inferInstance : Nonempty P.B.X)
    letI := (model Q).t1
    have hh : range P.val ⊆ g ⁻¹' {g (P.val x)} := by
      rintro _ ⟨y,rfl⟩
      exact coord_injective ((hv y).trans (hv x).symm)
    have ht := closure_minimal hh (isClosed_singleton.preimage hg.continuous)
    rw [P.closure_range] at ht
    exact hn ⟨_,fun y hy => congrArg coord (ht hy)⟩
  let U := fun i => (W i).pullback P.regular
  have hU : ∀ i, (U i).IsElliptic := h
  have hV : ellipticSum hU = WeightedVariation.pullback P.regular (ellipticSum h) := by
    unfold ellipticSum joint
    rw [WeightedVariation.pullback_sum,List.map_ofFn]
    rfl
  have hf := finite_scalar_height (B:=P.B) T.stable hp hU (hg.comp P.regular)
    (scalar_finite_fiber (hg.comp P.regular) hp hn') (fun σ x => by
      change coord (g (T.val (T.stable.act σ x))) = _
      rw [T.act_val,hσ]
      rfl) H k
  rw [hV] at hf
  apply ((hf.image P.val).union hc).subset
  rintro x ⟨⟨hx,hu⟩,hh⟩
  by_cases hz : x ∈ P.U
  · obtain ⟨y,rfl⟩ := P.range_val.symm.subset ⟨hz,hx⟩
    refine .inl ⟨y,⟨?_,hh⟩,rfl⟩
    change V.pointOrbitRank (P.val y) + 2 ≤ (V.pullback P.regular).data.a (whole P.B.X)
    rw [he]
    change V.pointOrbitRank (P.val y) < V.data.e Y at hu
    rw [Variation.source_defect_sdim,hd'] at hu
    omega
  exact .inr ⟨hx,hz⟩

end
end ZilberPink.ConjugateCount

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Factors DisjointCusp TriangleCusp AffineLine ConjugateCount ModelObj
noncomputable section

variable {k : ℕ} {Y : Subvariety (power k).X}

def ConstantSlot (Y : Subvariety (power k).X) (i : Fin k) : Prop :=
  ∃ v, ∀ x ∈ (Y : Set (power k).X), js (origin.slot line k) x i = v

theorem finite_invariant_below (hd : sdim Y ≤ 1)
    (ha : Chow.DefinedOverAlgebraics (power k).M.chow (Y : Set (power k).X))
    {i : Fin k} (hi : ¬ConstantSlot Y i) (H : ℝ) (e : ℕ) :
    {x ∈ DisjointCusp.below (TriangleCusp.joint k).V Y | polyHeight H e (js (origin.slot line k) x i)}.Finite := by
  let U := fun j => usual.variation.pullback (origin.slot_regular line k j)
  have hU : ∀ j, (U j).IsElliptic := fun _ => ⟨rfl,Equiv.refl _,rfl⟩
  have he : ellipticSum hU = TriangleCusp.joint k := by
    unfold ellipticSum Factors.joint TriangleCusp.joint ModelObj.joint ModelObj.slotList
    rw [List.ofFn_eq_map]
    rfl
  have hf := finite_scalar_below (B:=power k) (DisjointCusp.stable k) hd ha hU
    (regular_jMap.comp (origin.slot_regular line k i)) hi (fun σ x =>
      (congrArg jInvariant ((ordinary_parameters k).equivariant i σ x)).trans
        (map_jInvariant σ.toRingEquiv _).symm) H e
  rw [he] at hf
  exact hf

end
end ZilberPink.Legendre.ModularValuation

/-!
# Removing a fixed coordinate on an arithmetic modular curve

Work first with a full independent tuple. A match to a fixed
coordinate gives polynomial height in one nonconstant invariant.
Away from those matches, forgetting that coordinate subtracts one
from the rank both generically and at the point.
-/

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Factors DisjointCusp TriangleCusp AffineLine ConjugateCount ModelObj IncidenceCount
noncomputable section

variable {k : ℕ} {Y : Subvariety (power k).X}

private theorem singular_iff (x : Space twice) : jInvariant (coord x) ∈ Andre.singular ↔ coord x ∈ exceptional := by
  have h : coord x ≠ 0 ∧ coord x ≠ 1 := by simpa [twice] using coord_notMem x
  rw [exceptional_iff_singular_modulus h.1 h.2]
  exact ⟨fun ⟨z,h,h'⟩ => ⟨z,h.1,h.2,h'.symm⟩,fun ⟨z,h,h',he⟩ => ⟨z,⟨h,h'⟩,he.symm⟩⟩

theorem matched_iff (x : (power k).X) (i j : Fin k) :
    PeriodMatch (values (origin.slot line k) x i) (values (origin.slot line k) x j) ↔
      relatedJ (js (origin.slot line k) x i) (js (origin.slot line k) x j) :=
  IsogenyHeight.periodMatch_iff_correspondence (coord_notMem _) (coord_notMem _)

def fixedLoss (Y : Subvariety (power k).X) (i : Fin k) :=
  {x ∈ DisjointCusp.below (TriangleCusp.joint k).V Y | let u := values (origin.slot line k) x
    u i ∈ exceptional ∨ ∃ j, i ≠ j ∧ PeriodMatch (u i) (u j)}

theorem FixedSlots.finite_match (hd : sdim Y ≤ 1)
    (ha : Chow.DefinedOverAlgebraics (power k).M.chow (Y : Set (power k).X))
    (hr : (TriangleCusp.joint k).V.data.a Y = k) {i : Fin k} (hi : ConstantSlot Y i) :
    (fixedLoss Y i).Finite := by
  obtain ⟨b,hb,hfree⟩ := free_of_full hr
  obtain ⟨v,hv⟩ := hi
  have hn : v ∉ Andre.singular := by
    rw [←hv b hb]
    exact fun he => hfree.1 i ((singular_iff _).mp he)
  obtain ⟨H,e,he⟩ := fixed_related_height (algebraic_of_constant_invariant ha hv)
  let J := {j : Fin k // ¬ConstantSlot Y j}
  apply (finite_iUnion (fun j : J => finite_invariant_below hd ha j.property H e)).subset
  rintro x ⟨hx,hh|⟨j,hij,hm⟩⟩
  · apply False.elim
    apply hn
    rw [←hv x hx.1]
    exact (singular_iff _).mpr hh
  have hvj := (matched_iff x i j).mp hm
  rw [hv x hx.1] at hvj
  have hJ : ¬ConstantSlot Y j := by
    rintro ⟨w,hw⟩
    apply hfree.2 i j hij
    apply (matched_iff b i j).mpr
    rwa [hv b hb,hw b hb,←hw x hx.1]
  exact mem_iUnion.mpr ⟨⟨j,hJ⟩,hx,he _ hvj⟩

private theorem drop_class {m : ℕ} (u : Fin k → ℂ) (i : Fin k) (e : Fin m → Fin k)
    (hi : u i ∉ exceptional) (hn : ∀ j, ¬PeriodMatch (u i) (u (e j))) :
    (parameterClasses (u ∘ e)).ncard < (parameterClasses u).ncard := by
  let F i := {j | PeriodMatch (u i) (u j)}
  let D := parameterClasses u \ {F i}
  have hd : parameterClasses (u ∘ e) ⊆ (fun s => e ⁻¹' s) '' D := by
    rintro _ ⟨j,hj,rfl⟩
    refine ⟨F (e j),⟨⟨e j,hj,rfl⟩,fun hh => hn j ?_⟩,rfl⟩
    exact (same_class_iff (periods u) i (e j)).mp hh.symm
  have hl : D ⊂ parameterClasses u := lt_of_le_of_ne diff_subset
    (fun he => (he.ge (show F i ∈ parameterClasses u from ⟨i,hi,rfl⟩)).2 rfl)
  exact ((ncard_le_ncard hd).trans (ncard_image_le (toFinite D))).trans_lt (ncard_lt_ncard hl)

/-- One-step deletion. Optimal finiteness is required only for the
projected curve. A match involving the deleted slot is handled by
the one-invariant estimate. -/
theorem FixedSlots.delete {Y : Subvariety (TriangleCusp.power (k+1)).X} (hd : sdim Y ≤ 1)
    (ha : Chow.DefinedOverAlgebraics (TriangleCusp.power (k+1)).M.chow (Y : Set (TriangleCusp.power (k+1)).X))
    (hr : (TriangleCusp.joint (k+1)).V.data.a Y = (k+1:ℕ)) {i : Fin (k+1)} (hi : ConstantSlot Y i)
    (hf : (optima (TriangleCusp.joint k).V.data.e
      (inside ((projection_regular i.succAbove).imageClosure Y : Set (power k).X))).Finite) :
    (optima (TriangleCusp.joint (k+1)).V.data.e (inside (Y : Set (TriangleCusp.power (k+1)).X))).Finite := by
  by_cases hd' : sdim Y = 1
  swap
  · exact finite_of_dim_lt_one _ (by omega)
  let e := i.succAbove
  let C := (projection_regular e).imageClosure Y
  obtain ⟨b,hb,hfree⟩ := free_of_full hr
  have he : Free (values (origin.slot line (k+1)) b ∘ e) := hfree.restrict Fin.succAbove_right_injective
  have hC : (TriangleCusp.joint k).V.data.a C = k :=
    select_full Y (origin.slot_regular line (k+1)) e ⟨b,hb,he⟩
  have hdim : sdim C ≤ 1 := ((projection_regular e).sdim_imageClosure_le Y).trans hd
  let Q := fun v : Vec k => (parameterClasses v).ncard + 2 ≤ k
  have hQ : {x ∈ (C : Set (power k).X) | Q (values (origin.slot line k) x)}.Finite := by
    apply ((curve_iff _ C hdim).mp hf).subset
    rintro x ⟨hx,hv⟩
    refine ⟨hx,?_⟩
    rw [Variation.source_defect_sdim,hC,rank_ordinary]
    unfold Q at hv
    omega
  have hb' : ¬Q (values (origin.slot line (k+1)) b ∘ e) := by
    unfold Q
    rw [he.rank,Nat.card_fin];omega
  have hs := finite_selected Y (origin.slot_regular line (k+1)) e hd ⟨b,hb,hb'⟩ hQ
  apply (curve_iff _ Y hd).mpr
  apply ((FixedSlots.finite_match hd ha hr hi).union hs).subset
  intro x hx
  by_cases hm : x ∈ fixedLoss Y i
  · exact .inl hm
  let u := values (origin.slot line (k+1)) x
  have hn : u i ∉ exceptional := fun ht => hm ⟨hx,Or.inl ht⟩
  have hh : ∀ j, ¬PeriodMatch (u i) (u (e j)) :=
    fun j hj => hm ⟨hx,Or.inr ⟨e j,(Fin.succAbove_ne i j).symm,hj⟩⟩
  have hlow := drop_class u i e hn hh
  refine Or.inr ⟨hx.1,?_⟩
  have ht := hx.2
  rw [Variation.source_defect_sdim,hd',hr,rank_ordinary] at ht
  change (parameterClasses (u ∘ e)).ncard + 2 ≤ k
  change ((parameterClasses u).ncard:ℤ) < ((k+1:ℕ):ℤ)-1 at ht
  omega

end
end ZilberPink.Legendre.ModularValuation

/-!
# Tests on moving slots

Only full projections onto three and four moving coordinates
remain. In the cube, forgetting a constant leaves the known
two-coordinate case. For two disjoint pairs in four coordinates
the fixed coordinate is itself involved in a match.
-/

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Factors DisjointCusp TriangleCusp AffineLine ConjugateCount ModelObj IncidenceCount
noncomputable section

def AllMoving {k : ℕ} (Y : Subvariety (power k).X) : Prop := ∀ i, ¬ConstantSlot Y i

theorem FixedSlots.finite_three {Y : Subvariety (power 3).X}
    (hd : sdim Y ≤ 1) (ha : Chow.DefinedOverAlgebraics (power 3).M.chow (Y : Set (power 3).X))
    (hr : (TriangleCusp.joint 3).V.data.a Y = 3) (hi : ¬AllMoving Y) :
    (optima (TriangleCusp.joint 3).V.data.e (inside (Y : Set (power 3).X))).Finite := by
  unfold AllMoving at hi
  push Not at hi
  obtain ⟨i,hi⟩ := hi
  apply FixedSlots.delete (k:=2) hd ha hr hi
  apply (ordinary_decomposition 2).finite_optima_of_domain_le_two (origin.slot_regular line 2)
  exact ((TriangleCusp.joint 2).V.domain_mono (le_whole _)).trans_eq (standard_power_domain origin 2)

private theorem disjoint_match {u : Fin 4 → ℂ} (h : TwoPairs u) (i : Fin 4) :
    ∃ j, i ≠ j ∧ PeriodMatch (u i) (u j) := by
  fin_cases i
  · exact ⟨1,by decide,h.1⟩
  · exact ⟨0,by decide,Related.symm h.1⟩
  · exact ⟨3,by decide,h.2⟩
  · exact ⟨2,by decide,Related.symm h.2⟩

theorem FixedSlots.finite_pairs {Y : Subvariety (power 4).X}
    (hd : sdim Y ≤ 1) (ha : Chow.DefinedOverAlgebraics (power 4).M.chow (Y : Set (power 4).X))
    (hr : (TriangleCusp.joint 4).V.data.a Y = 4) (hi : ¬AllMoving Y) :
    (coincidences Y).Finite := by
  unfold AllMoving at hi
  push Not at hi
  obtain ⟨i,hi⟩ := hi
  apply (FixedSlots.finite_match hd ha hr hi).subset
  rintro x ⟨hx,hm⟩
  refine ⟨⟨hx,?_⟩,Or.inr (disjoint_match hm i)⟩
  rw [Variation.source_defect_sdim,hr,rank_ordinary]
  have hh := hm.rank
  omega

/-- On a curve with at most two moving modular invariants, all
the constants are allowed, including algebraic non-CM values. -/
theorem FixedSlots.two_moving {S : ModelObj} {I : Type} [Finite I]
    {f : I → S.X → Space twice} {W : WeightedVariation S.M 1}
    (P : Parameters W (values f)) (hf : ∀ i, S.M.RegularInCharts line.M (f i))
    {Y : Subvariety S.X} (hd : sdim Y ≤ 1) (J : Finset I) (hJ : J.card ≤ 2)
    (hc : ∀ i ∉ J, ∃ v, ∀ x ∈ (Y : Set S.X), jInvariant (coord (f i x)) = v) :
    (optima W.V.data.e (inside (Y : Set S.X))).Finite := by
  classical
  have hn {k : ℕ} (hk : 3 ≤ k) (e : Fin k → I)
      (hr : (TriangleCusp.joint k).V.data.a ((select_regular hf e).imageClosure Y) = k) :
      ¬AllMoving ((select_regular hf e).imageClosure Y) := by
    intro hm
    have hi := injective_of_full_selection hf (e:=e) (Y:=Y) hr
    have hs : Finset.univ.image e ⊆ J := by
      refine Finset.image_subset_iff.mpr fun i _ => ?_
      by_contra ht
      obtain ⟨v,hv⟩ := hc (e i) ht
      apply hm i
      refine ⟨v,?_⟩
      apply closure_minimal _ (closed_js (origin.slot_regular line k) (i:=i) v)
      rintro _ ⟨x,hx,rfl⟩
      exact (congrArg jInvariant (congrFun (select_values e x) i)).trans (hv x hx)
    have ht := Finset.card_le_card hs
    rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin] at ht
    omega
  apply finite_curve_of_tests P hf hd
  · intro e C hr
    by_cases ha : Chow.DefinedOverAlgebraics (power 3).M.chow (C : Set (power 3).X)
    · exact FixedSlots.finite_three (((select_regular hf e).sdim_imageClosure_le Y).trans hd) ha hr (hn le_rfl e hr)
    exact cube_finite_nonarithmetic C ha
  intro e C hr
  have hd' := ((select_regular hf e).sdim_imageClosure_le Y).trans hd
  by_cases ha : Chow.DefinedOverAlgebraics (power 4).M.chow (C : Set (power 4).X)
  · exact FixedSlots.finite_pairs hd' ha hr (hn (by decide) e hr)
  exact finite_pairs_nonarithmetic hd' hr ha

def MovingTriples : Prop :=
  ∀ Y : Subvariety (power 3).X, sdim Y = 1 → (TriangleCusp.joint 3).V.data.a Y = 3 →
    Chow.DefinedOverAlgebraics (power 3).M.chow (Y : Set (power 3).X) → AllMoving Y →
    (TriangleCusp.joint 3).V.BoundsArithmeticPoints Y

def MovingPairs : Prop :=
  ∀ Y : Subvariety (power 4).X, sdim Y = 1 → (TriangleCusp.joint 4).V.data.a Y = 4 →
    Chow.DefinedOverAlgebraics (power 4).M.chow (Y : Set (power 4).X) → AllMoving Y →
    (algebraicPairs Y).Finite

theorem FixedSlots.moving_iff : CurveFiniteness ↔ MovingTriples ∧ MovingPairs := by
  rw [curveFiniteness_iff_arithmetic]
  constructor
  · rintro ⟨h₃,h₄⟩
    exact ⟨fun Y hd hr ha _ => h₃ Y hd hr ha,fun Y hd hr ha _ => h₄ Y hd hr ha⟩
  rintro ⟨h₃,h₄⟩
  constructor
  · intro Y hd hr ha
    by_cases hi : AllMoving Y
    · exact h₃ Y hd hr ha hi
    exact (Variation.boundsDrops_of_finite (FixedSlots.finite_three hd.le ha hr hi)).arithmeticPoints
  intro Y hd hr ha
  by_cases hi : AllMoving Y
  · exact h₄ Y hd hr ha hi
  exact (finite_pairs_iff_algebraic hd.le hr).mp (FixedSlots.finite_pairs hd.le ha hr hi)

variable {k : ℕ} {f : Fin k → Polynomial ℂ}

def MovingSlices (f : Fin k → Polynomial ℂ) : Prop :=
  ∀ ⦃m : ℕ⦄, m = 3 ∨ m = 4 → ∀ (e : Fin m → Fin k) (Y : Subvariety (power m).X),
    sdim Y ≤ 1 → (TriangleCusp.joint m).V.data.a Y = m →
    Chow.DefinedOverAlgebraics (power m).M.chow (Y : Set (power m).X) →
    (Y : Set (power m).X) ⊆ polynomialCurve (f ∘ e) → AllMoving Y →
    (optima (TriangleCusp.joint m).V.data.e (inside (Y : Set (power m).X))).Finite

theorem FixedSlots.slices_iff : ArithmeticSlices f ↔ MovingSlices f := by
  constructor
  · exact fun H m hm e Y hd hr ha hs _ => H hm e Y hd hr ha hs
  intro H m _ e Y hd _ _ hs
  apply finite_curve_of_tests (ordinary_decomposition m) (origin.slot_regular line m) hd
  · intro c C hc
    by_cases ha : Chow.DefinedOverAlgebraics (power 3).M.chow (C : Set (power 3).X)
    swap
    · exact cube_finite_nonarithmetic C ha
    have hd' := ((projection_regular c).sdim_imageClosure_le Y).trans hd
    by_cases hv : AllMoving C
    · exact H (Or.inl rfl) (e ∘ c) C hd' hc ha (polynomialCurve_projection hs c) hv
    exact FixedSlots.finite_three hd' ha hc hv
  intro c C hc
  have hd' := ((projection_regular c).sdim_imageClosure_le Y).trans hd
  by_cases ha : Chow.DefinedOverAlgebraics (power 4).M.chow (C : Set (power 4).X)
  swap
  · exact finite_pairs_nonarithmetic hd' hc ha
  by_cases hv : AllMoving C
  · exact finite_pairs_of_finite hd' hc (H (Or.inr rfl) (e ∘ c) C hd' hc ha
      (polynomialCurve_projection hs c) hv)
  exact FixedSlots.finite_pairs hd' ha hc hv

/-- Adjoining arbitrary complex constants preserves the arithmetic
slice criterion, with no conditions on their mutual isogenies. -/
theorem FixedSlots.adjoin_constants
    (hf : ∀ ⦃m : ℕ⦄, m = 3 ∨ m = 4 → ∀ (e : Fin m → Fin k),
      (∀ i, f (e i) ∉ range Polynomial.C) → ArithmeticSlices (f ∘ e)) :
    ArithmeticSlices f := by
  apply FixedSlots.slices_iff.mpr
  intro m hm e Y _ _ _ hs hi
  apply ArithmeticSlices.finite_over _ hs
  apply hf hm e
  rintro i ⟨v,hv⟩
  apply hi i
  refine ⟨v,fun x hx => ?_⟩
  obtain ⟨t,ht⟩ := hs hx
  simpa only [Function.comp_apply,←hv,Polynomial.eval_C] using ht i

theorem FixedSlots.translated {d : ℕ} {l : ℚ} {b : Fin k → ℂ}
    (hd : 0 < d) (hl : l ≠ 0) (hb : rationalDifferences b)
    (hf : ∀ i, f i ∈ (fun p => Polynomial.taylor (b i) p) '' weightedCoordinates d l ∪ range Polynomial.C) :
    ArithmeticSlices f := by
  refine FixedSlots.adjoin_constants fun m _ e hm => translated_slices (b:=b ∘ e) hd hl
    (fun i j => hb (e i) (e j)) (fun i => ?_)
  exact Or.inl ((hf (e i)).resolve_right (hm i))

theorem FixedSlots.weighted {d : ℕ} {l : ℚ} (hd : 0 < d) (hl : l ≠ 0)
    (hf : ∀ i, f i ∈ weightedCoordinates d l ∪ range Polynomial.C) : ArithmeticSlices f := by
  refine FixedSlots.adjoin_constants fun m _ e hm => weighted_slices hd hl fun i => ?_
  exact Or.inl ((hf (e i)).resolve_right (hm i))

end
end ZilberPink.Legendre.ModularValuation
