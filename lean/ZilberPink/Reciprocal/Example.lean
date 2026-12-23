import ZilberPink.Reciprocal.Curves
import ZilberPink.HeckeSlicesBound

/-!
# A quartic curve with an ordinary exceptional point
-/

/-!
## A reciprocal quartic curve through an ordinary diagonal point

Two scalar equations cannot isolate a point of a threefold. On
their intersection each shifted fourth power determines the other
two. This gives finite fibers for all three projections.
-/

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Factors DisjointCusp TriangleCusp ModelObj
noncomputable section

private abbrev A := power 3
private abbrev raised (x : A.X) (i : Fin 3) := (invariant x i - 768)^4

private def cuts : Set A.X :=
  {x | (257/16 - raised x 0) * raised x 1 = 1 ∧
       (255/16 + raised x 0) * raised x 2 = 1}

open MvPolynomial

private def leftCut : PrimeChart.Pol 3 :=
  (C (257/16) - (X 0 - C 768)^4) * (X 1 - C 768)^4 - 1

private def rightCut : PrimeChart.Pol 3 :=
  (C (255/16) + (X 0 - C 768)^4) * (X 2 - C 768)^4 - 1

private theorem cuts_eq : cuts = {x : A.X | eval (invariant x) leftCut = 0} ∩
    {x : A.X | eval (invariant x) rightCut = 0} := by
  ext x
  simp only [cuts, raised, leftCut, rightCut, mem_inter_iff, mem_setOf_eq,
    map_sub, map_add, map_mul, map_pow, eval_X, eval_C, map_one, sub_eq_zero]

private theorem cuts_closed : IsClosed cuts := by
  rw [cuts_eq]
  exact (HeckeExcess.closed_test leftCut).inter (HeckeExcess.closed_test rightCut)

private theorem cuts_defined : Chow.DefinedOverAlgebraics A.M.chow cuts := by
  apply (DisjointCusp.stable 3).defined_of_mapsTo cuts_closed
  intro σ x hx
  simp only [cuts, mem_setOf_eq, raised, invariant_act] at hx ⊢
  constructor
  · simpa only [map_sub, map_mul, map_div₀, map_pow, map_ofNat, map_one] using congrArg σ hx.1
  · simpa only [map_sub, map_add, map_mul, map_div₀, map_pow, map_ofNat, map_one] using congrArg σ hx.2

private theorem analytic_cut (p : PrimeChart.Pol 3) (x : A.X) :
    A.M.GermAnalytic (fun z (_ : Fin 1) => eval (invariant z) p) x := by
  let f := fun (z : (target 3).X) (_ : Fin 1) => eval (tupleJ z) p
  have h : (target 3).M.GermAnalytic f (invariants 3 x) := by
    let j : Fin (target 3).n := (0 : Fin 4)
    refine ⟨j, AffinePrincipal.nonzero _ _, fun (v : Vec 4) (_ : Fin 1) => eval (Fin.tail v) p,
      ?_, (target 3).M.near_of_forall _ fun _ => rfl⟩
    exact analyticAt_pi_iff.mpr fun _ =>
      AnalyticAt.aeval_mvPolynomial (fun i => analyticAt_pi_iff.mp analyticAt_id i.succ) p
  have he : f ∘ invariants 3 = fun z (_ : Fin 1) => eval (invariant z) p := by
    funext z i
    exact congrArg (fun v => eval v p) (tupleJ_into _)
  rw [← he]
  exact (regular_invariants 3).pull_germAnalytic h

private theorem component_pos {Y : Subvariety A.X} (hY : Y ∈ maximalMembers (inside cuts)) :
    0 < sdim Y := by
  letI := A.M.noetherian
  letI := A.M.t1
  obtain ⟨x, hx⟩ := Y.isIrreducible.nonempty
  have hp : ZilberPink.point x ≤ Y := singleton_subset_iff.mpr hx
  rcases hp.eq_or_lt with rfl | hl
  · obtain ⟨D, hD, hn, hs⟩ := exists_component_isolation cuts_closed hY
    have hxD : x ∉ D := fun h => hn (singleton_subset_iff.mpr h)
    have he : x ∈ cuts := hY.1 hx
    rw [cuts_eq] at he
    have h := ProjectiveModel.sdim_le_of_isolated_cut (Y := whole A.X) (mem_univ x)
      (analytic_cut leftCut x) (analytic_cut rightCut x)
      ((A.M.near_of_isOpen hD.isOpen_compl hxD).mono fun y hy _ h₁ h₂ =>
        (hs (show y ∈ cuts from cuts_eq.symm ▸
          ⟨(congrFun h₁ 0).trans he.1, (congrFun h₂ 0).trans he.2⟩)).resolve_right hy)
    rw [HeckeExcess.dimension_whole 3] at h
    omega
  exact lt_of_le_of_lt (Int.natCast_nonneg _) (sdim_strictMono A.smooth.1 hl)

private theorem factors_eq_iff {a b c d : ℂ} (h : a*b = 1) (h' : c*d = 1) :
    a = c ↔ b = d := by
  have h₀ : a*b ≠ 0 := h ▸ one_ne_zero
  constructor
  · rintro rfl
    exact mul_left_cancel₀ (left_ne_zero_of_mul h₀) (h.trans h'.symm)
  rintro rfl
  exact mul_right_cancel₀ (right_ne_zero_of_mul h₀) (h.trans h'.symm)

private theorem raised_eq {x y : A.X} (hx : x ∈ cuts) (hy : y ∈ cuts)
    (i : Fin 3) (he : raised x i = raised y i) : raised x = raised y := by
  have h₁ : raised x 0 = raised y 0 ↔ raised x 1 = raised y 1 := by
    simpa only [sub_right_inj] using factors_eq_iff hx.1 hy.1
  have h₂ : raised x 0 = raised y 0 ↔ raised x 2 = raised y 2 := by
    simpa only [add_right_inj] using factors_eq_iff hx.2 hy.2
  have h₀ : raised x 0 = raised y 0 := by
    fin_cases i
    · exact he
    · exact h₁.mpr he
    · exact h₂.mpr he
  funext j
  fin_cases j
  · exact h₀
  · exact h₁.mp h₀
  · exact h₂.mp h₀

private theorem roots_finite (v : ℂ) : {u : ℂ | (u-768)^4 = v}.Finite := by
  let p := Polynomial.X^4 - Polynomial.C v
  have hp : p ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by decide) v
  have hi : Function.Injective (fun u : ℂ => u-768) := fun _ _ => sub_left_inj.mp
  apply ((Polynomial.finite_setOf_isRoot hp).preimage hi.injOn).subset
  intro u hu
  change p.eval (u-768) = 0
  simpa only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] using hu

private theorem finite_cut_slot (i : Fin 3) (v : ℂ) :
    {x ∈ cuts | invariant x i = v}.Finite := by
  rcases {x ∈ cuts | invariant x i = v}.eq_empty_or_nonempty with he | ⟨x, hx, hv⟩
  · rw [he]
    exact finite_empty
  have hf := Set.Finite.pi' (fun j => roots_finite (raised x j))
  apply (hf.biUnion (fun u _ => finite_invariants 3 (into u))).subset
  rintro y ⟨hy, hw⟩
  have he : raised y = raised x := raised_eq hy hx i (congrArg (fun z : ℂ => (z-768)^4) (hw.trans hv.symm))
  exact mem_iUnion₂.mpr ⟨invariant y, fun j => congrFun he j, rfl⟩

private theorem component_curve {Y : Subvariety A.X} (hY : Y ∈ maximalMembers (inside cuts)) :
    sdim Y = 1 ∧ AllMoving Y := by
  letI := A.M.t1
  have hp := component_pos hY
  have hd : sdim Y ≤ 1 := by
    let h := origin.slot_regular line 3 0
    have hf (y : line.X) : (ProjectiveModel.fiberIn (origin.slot line 3 0) Y y).Finite := by
      apply (finite_cut_slot 0 (jInvariant (AffineLine.coord y))).subset
      rintro z ⟨hz, he⟩
      exact ⟨hY.1 hz, congrArg (jInvariant ∘ AffineLine.coord) he⟩
    rw [← h.dimension_of_finite_fiberIn Y hf, ← AffineLine.sdim_whole twice]
    exact (sdim_strictMono line.smooth.1).monotone (le_whole _)
  refine ⟨by omega, ?_⟩
  rintro i ⟨v, hv⟩
  have hf : (Y : Set A.X).Finite := (finite_cut_slot i v).subset fun x hx => ⟨hY.1 hx, hv x hx⟩
  have hy : (Y : Set A.X).Subsingleton := by
    by_contra hn
    exact Y.isIrreducible.isConnected.isPreconnected.infinite_of_nontrivial
      (not_subsingleton_iff.mp hn) hf
  obtain ⟨x, hx⟩ := Y.isIrreducible.nonempty
  have he : Y = ZilberPink.point x := SetLike.coe_injective (hy.eq_singleton_of_mem hx)
  rw [he, A.point_dim] at hp
  exact lt_irrefl _ hp

/-- An arithmetic curve through a diagonal point with nonintegral rational invariant.
All three classical modular invariants vary on the curve. -/
theorem exists_quartic_curve :
    ∃ (Y : Subvariety (power 3).X) (x : (power 3).X),
      sdim Y = 1 ∧ AllMoving Y ∧ Chow.DefinedOverAlgebraics (power 3).M.chow (Y : Set (power 3).X) ∧
      x ∈ (Y : Set (power 3).X) ∧ (∀ i, origin.slot line 3 i x = origin.slot line 3 0 x) ∧
      (∀ i, invariant x i = 1537/2) ∧
      ∀ z ∈ (Y : Set (power 3).X),
        (257/16 - (invariant z 0 - 768)^4) * (invariant z 1 - 768)^4 = 1 ∧
        (255/16 + (invariant z 0 - 768)^4) * (invariant z 2 - 768)^4 = 1 := by
  letI := A.M.noetherian
  letI := A.M.t1
  obtain ⟨y, hy, he, hh⟩ := exists_jInvariant (1537/2)
  let v := AffineLine.of (F := twice) y (by simp [twice, hy, he])
  let f (_ : Fin 3) (_ : origin.X) := v
  let x := select (S := origin) f id (Classical.arbitrary origin.X)
  have hx (i : Fin 3) : AffineLine.coord (origin.slot line 3 i x) = y :=
    congrFun (select_values (f := f) id (Classical.arbitrary origin.X)) i
  have hj (i : Fin 3) : invariant x i = 1537/2 := (congrArg jInvariant (hx i)).trans hh
  have hc : x ∈ cuts := by norm_num [cuts, raised, hj]
  obtain ⟨Y, hY, hxY⟩ := exists_maximal_inside cuts_closed (Z := ZilberPink.point x) (singleton_subset_iff.mpr hc)
  obtain ⟨hd, hm⟩ := component_curve hY
  exact ⟨Y, x, hd, hm, (DisjointCusp.stable 3).component_defined cuts_closed cuts_defined hY, hxY rfl,
    fun i => AffineLine.coord_injective ((hx i).trans (hx 0).symm), hj, hY.1⟩

end
end ZilberPink.Legendre.ModularValuation

/-!
## Generic and exceptional orbit dimensions on a reciprocal quartic

In a moving slot the invariant assumes every sufficiently large
integer value. At such values in the second slot the first and
third invariants are nonintegral. At such values in the third
slot the first invariant is nonintegral. A modular match
preserves integrality, so each pair fails to match somewhere.
-/

namespace ZilberPink.Legendre.ModularValuation

open Set Function Coordinates Factors DisjointCusp TriangleCusp AffineLine ModelObj CM
noncomputable section

variable {Y : Subvariety (power 3).X}

private theorem large_integer (hd : sdim Y = 1) (hm : AllMoving Y) (i : Fin 3) :
    ∃ z ∈ (Y : Set (power 3).X), ∃ n : ℕ, 16 < n ∧ invariant z i - 768 = n := by
  let h := origin.slot_regular line 3 i
  have hf (v : line.X) : (ProjectiveModel.fiberIn (origin.slot line 3 i) Y v).Finite := by
    apply (finite_invariant_fiber hd.le (hm i) (jInvariant (coord v))).subset
    rintro z ⟨hz, he⟩
    exact ⟨hz, congrArg (jInvariant ∘ coord) he⟩
  have he : sdim (h.imageClosure Y) = 1 := (h.dimension_of_finite_fiberIn Y hf).trans hd
  have hw : h.imageClosure Y = whole line.X := by
    by_contra hn
    have ht := sdim_strictMono line.smooth.1 (lt_of_le_of_ne (le_whole _) hn)
    rw [he, AffineLine.sdim_whole twice] at ht
    exact lt_irrefl _ ht
  have ht := h.finite_omitted_of_image_dim Y he.le
  rw [hw] at ht
  by_contra hn
  apply infinite_range_of_injective (Nat.cast_injective (R := ℂ))
  apply (ht.image (fun v => jInvariant (coord v) - 785)).subset
  rintro t ⟨n, rfl⟩
  obtain ⟨a, h₀, h₁, ha⟩ := exists_jInvariant ((n : ℂ) + 785)
  let v : line.X := AffineLine.of a (by simp [twice, h₀, h₁])
  have hv : jInvariant (coord v) = (n : ℂ) + 785 := ha
  refine ⟨v, ⟨mem_univ v, ?_⟩, by dsimp only; rw [hv, add_sub_cancel_right]⟩
  rintro ⟨z, hz, hev⟩
  apply hn
  refine ⟨z, hz, n+17, by omega, ?_⟩
  change jInvariant (coord (origin.slot line 3 i z)) - 768 = _
  rw [hev, hv, Nat.cast_add, Nat.cast_ofNat]
  ring

private theorem integral_obstruction {a b : ℤ} (ha : 0 < a) (hb : a < b)
    {x : ℂ} (hx : x ∈ O) (he : x * (b : ℂ) = a) : False := by
  have hne : (b : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (ha.trans hb).ne'
  have eqn : x = (algebraMap ℚ ℂ) ((a : ℚ) / b) := by
    rw [map_div₀, map_intCast, map_intCast, eq_div_iff hne]
    exact he
  change IsIntegral ℤ x at hx
  rw [eqn] at hx
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    ((isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp hx)
  change (m : ℚ) = (a : ℚ) / b at hm
  have h₀ : (0 : ℚ) < m := hm.symm ▸ div_pos (Int.cast_pos.mpr ha) (Int.cast_pos.mpr (ha.trans hb))
  have h₁ : (m : ℚ) < 1 := hm.symm ▸ (div_lt_one (Int.cast_pos.mpr (ha.trans hb))).mpr (Int.cast_lt.mpr hb)
  have hl : 0 < m := by exact_mod_cast h₀
  have hu : m < 1 := by exact_mod_cast h₁
  omega

private theorem fourth_large {n : ℕ} (hn : 16 < n) : 16 < (n : ℤ)^4 := by
  have h : (16 : ℤ) < n := by exact_mod_cast hn
  calc
    16 < (16 : ℤ)^4 := by decide
    _ ≤ (n : ℤ)^4 := pow_le_pow_left₀ (by decide) h.le _

private theorem mismatch_left {a b c : ℂ} (h₁ : (257/16 - a^4)*b^4 = 1)
    (h₂ : (255/16 + a^4)*c^4 = 1) {n : ℕ} (hn : 16 < n) (hb : b = n) :
    a ∉ O ∧ b ∈ O ∧ c ∉ O := by
  subst b
  have hm := fourth_large hn
  refine ⟨fun ha => ?_, natCast_mem O n, fun hc => ?_⟩
  · have hp : (257 : ℂ) - 16*a^4 ∈ O :=
      O.sub_mem (natCast_mem O 257) (O.mul_mem (natCast_mem O 16) (O.pow_mem ha 4))
    apply integral_obstruction (by decide) hm hp
    push_cast
    linear_combination 16*h₁
  apply integral_obstruction (a := (n : ℤ)^4) (b := 32*(n : ℤ)^4 - 1)
    (by omega) (by omega) (O.pow_mem hc 4)
  push_cast
  linear_combination c^4*h₁ + (n : ℂ)^4*h₂

private theorem mismatch_right {a c : ℂ} (h₂ : (255/16 + a^4)*c^4 = 1)
    {n : ℕ} (hn : 16 < n) (hc : c = n) : a ∉ O ∧ c ∈ O := by
  subst c
  refine ⟨fun ha => ?_, natCast_mem O n⟩
  have hp : (255 : ℂ) + 16*a^4 ∈ O :=
    O.add_mem (natCast_mem O 255) (O.mul_mem (natCast_mem O 16) (O.pow_mem ha 4))
  apply integral_obstruction (by decide) (fourth_large hn) hp
  push_cast
  linear_combination 16*h₂

private theorem shifted_match {z : (power 3).X} {i j : Fin 3}
    (h : PeriodMatch (values (origin.slot line 3) z i) (values (origin.slot line 3) z j)) :
    invariant z i - 768 ∈ O ↔ invariant z j - 768 ∈ O := by
  have e (b : ℂ) : b - 768 ∈ O ↔ b ∈ O :=
    ⟨fun h => by simpa using O.add_mem h (natCast_mem O 768), fun h => O.sub_mem h (natCast_mem O 768)⟩
  rw [e, e]
  exact periodMatch_iff O.toSubring (coord_notMem _) (coord_notMem _) h

private theorem center_rank {x : (power 3).X} (hj : ∀ i, invariant x i = 1537/2) :
    (TriangleCusp.joint 3).V.pointOrbitRank x = 1 := by
  let u := values (origin.slot line 3) x
  have he : ∀ i, u i ∉ exceptional := by
    intro i hi
    apply Node.HeckeTarget.quartic_ordinary_match.2.2.2.2
    rw [Andre.singular_eq]
    exact ⟨u i, hi, hj i⟩
  have hn : (parameterClasses u).Nonempty := ⟨_, 0, he 0, rfl⟩
  have hl := (ncard_pos (toFinite _)).mpr hn
  have hu : (parameterClasses u).ncard ≤ 1 := by
    apply (ncard_le_one (toFinite _)).mpr
    rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩
    exact (same_class_iff (periods u) i j).mpr (ShiftPlane.periodMatch_of_eq
      (coord_notMem (origin.slot line 3 i x)) (coord_notMem (origin.slot line 3 j x))
      ((hj i).trans (hj j).symm))
  rw [rank_ordinary]
  change ((parameterClasses u).ncard : ℤ) = 1
  omega

theorem quartic_ranks (hd : sdim Y = 1) (hm : AllMoving Y)
    {x : (power 3).X} (hx : x ∈ (Y : Set (power 3).X)) (hj : ∀ i, invariant x i = 1537/2)
    (hh : ∀ z ∈ (Y : Set (power 3).X),
      (257/16 - (invariant z 0 - 768)^4)*(invariant z 1 - 768)^4 = 1 ∧
      (255/16 + (invariant z 0 - 768)^4)*(invariant z 2 - 768)^4 = 1) :
    (TriangleCusp.joint 3).V.data.a Y = 3 ∧ (TriangleCusp.joint 3).V.pointOrbitRank x = 1 := by
  refine ⟨?_, center_rank hj⟩
  obtain ⟨t, _, p, hr⟩ := (ordinary_decomposition 3).domain_pattern (origin.slot_regular line 3) Y
  have hf : Free (values (origin.slot line 3) t) := by
    constructor
    · intro i hi
      apply Node.HeckeTarget.quartic_ordinary_match.2.2.2.2
      rw [Andre.singular_eq]
      exact ⟨_, hi, (congrArg jInvariant (p.fixed i hi x hx)).symm.trans (hj i)⟩
    intro i j hn h
    obtain ⟨y, hy, n, hn', he⟩ := large_integer hd hm 1
    obtain ⟨z, hz, m, hm', he'⟩ := large_integer hd hm 2
    obtain ⟨hy₀, hy₁, hy₂⟩ := mismatch_left (hh y hy).1 (hh y hy).2 hn' he
    obtain ⟨hz₀, hz₂⟩ := mismatch_right (hh z hz).2 hm' he'
    have ey := shifted_match (p.related hy h)
    have ez := shifted_match (p.related hz h)
    fin_cases i <;> fin_cases j
    · exact hn rfl
    · exact hy₀ (ey.mpr hy₁)
    · exact hz₀ (ez.mpr hz₂)
    · exact hy₀ (ey.mp hy₁)
    · exact hn rfl
    · exact hy₂ (ey.mp hy₁)
    · exact hz₀ (ez.mp hz₂)
    · exact hy₂ (ey.mpr hy₁)
    · exact hn rfl
  rw [hf.rank, Nat.card_fin] at hr
  exact hr

end
end ZilberPink.Legendre.ModularValuation

/-!
## A curve with a nonempty finite set of excessive orbit losses
-/

namespace ZilberPink.Legendre.ModularValuation
open Set Coordinates Factors DisjointCusp TriangleCusp AffineLine ModelObj
noncomputable section

/-- The generic orbit dimension is three on the exhibited arithmetic curve.
It drops to one at an ordinary diagonal point. The set of all points
losing more orbit dimensions than the dimension of the curve is finite. -/
theorem quartic_example :
    let V := (TriangleCusp.joint 3).V
    ∃ (Y : Subvariety (power 3).X) (x : (power 3).X),
      sdim Y = 1 ∧ Chow.DefinedOverAlgebraics (power 3).M.chow (Y : Set (power 3).X) ∧
      (∀ z ∈ (Y : Set (power 3).X),
        (257/16 - (invariant z 0 - 768)^4) * (invariant z 1 - 768)^4 = 1 ∧
        (255/16 + (invariant z 0 - 768)^4) * (invariant z 2 - 768)^4 = 1) ∧
      (∀ i, invariant x i = 1537/2) ∧ V.data.a Y = 3 ∧ V.pointOrbitRank x = 1 ∧
      x ∈ DisjointCusp.below V Y ∧ (DisjointCusp.below V Y).Finite ∧
      (optima V.data.e (inside (Y : Set (power 3).X))).Finite := by
  intro V
  obtain ⟨Y, x, hd, hm, ha, hx, _, hj, hh⟩ := exists_quartic_curve
  obtain ⟨hg, hp⟩ := quartic_ranks hd hm hx hj hh
  have hf := quartic_loss hd.le (fun z hz => (hh z hz).1)
  refine ⟨Y, x, hd, ha, hh, hj, hg, hp, ⟨hx, ?_⟩, hf, (curve_iff V Y hd.le).mpr hf⟩
  change V.pointOrbitRank x < V.data.e Y
  rw [Variation.source_defect_sdim, hd, show V.data.a Y = 3 from hg, show V.pointOrbitRank x = 1 from hp]
  norm_num

end
end ZilberPink.Legendre.ModularValuation
