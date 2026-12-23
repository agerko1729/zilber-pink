import ZilberPink.Reciprocal.Example
import ZilberPink.BoundaryMatch.Finiteness

/-!
# A curve with a simultaneous pole and two finite limits at a different pole
-/

/-!
## Shifted coordinates and the diagonal point
-/

namespace ZilberPink.Legendre.ModularValuation

open private analytic_cut integral_obstruction from ZilberPink.Reciprocal.Example

namespace EndpointValues

open Set Coordinates Factors DisjointCusp TriangleCusp ModelObj
noncomputable section

private abbrev A := power 3
def shift (x : (power 3).X) (i : Fin 3) := invariant x i - 1728

private theorem roots_finite (v : ℂ) : {u : ℂ | (u-1728)^2 = v}.Finite := by
  let p := Polynomial.X^2 - Polynomial.C v
  have hp : p ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by decide) v
  have hi : Function.Injective (fun u : ℂ => u-1728) := fun _ _ => sub_left_inj.mp
  apply ((Polynomial.finite_setOf_isRoot hp).preimage hi.injOn).subset
  intro u hu
  change p.eval (u-1728) = 0
  simpa only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] using hu

open CM CM.PoleLimits

theorem common_limit : (1728:ℂ) ∈ Andre.singular := by
  refine ⟨Complex.I, ⟨by simp, 0, -1, ?_⟩, Delta.J_I⟩
  simp [Complex.I_sq]

open AffineLine Function

variable {Y : Subvariety (power 3).X}

private theorem cofinite_source (hd : sdim Y = 1) (hm : AllMoving Y) :
    {u : ℂ | ¬∃ x ∈ (Y : Set (power 3).X), shift x 0 = u}.Finite := by
  let h := origin.slot_regular line 3 0
  have hf (v : line.X) : (ProjectiveModel.fiberIn (origin.slot line 3 0) Y v).Finite := by
    apply (finite_invariant_fiber hd.le (hm 0) (jInvariant (coord v))).subset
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
  apply (ht.image (fun v => jInvariant (coord v) - 1728)).subset
  intro u hu
  obtain ⟨a, h₀, h₁, ha⟩ := exists_jInvariant (u + 1728)
  let v : line.X := AffineLine.of a (by simp [twice, h₀, h₁])
  have hv : jInvariant (coord v) - 1728 = u := by change jInvariant a - 1728 = u; rw [ha, add_sub_cancel_right]
  refine ⟨v, ⟨mem_univ v, ?_⟩, hv⟩
  rintro ⟨z, hz, hev⟩
  apply hu
  exact ⟨z, hz, (congrArg (fun w => jInvariant (coord w)-1728) hev).trans hv⟩

private theorem progression (hd : sdim Y = 1) (hm : AllMoving Y) (k : ℂ) :
    ∃ z ∈ (Y : Set (power 3).X), ∃ n : ℕ, shift z 0 = (n:ℂ)*3 + k := by
  have hi : Injective (fun n : ℕ => (n:ℂ)*3+k) := by
    intro n m h
    have he : (n:ℂ) = m := by linear_combination h/3
    exact_mod_cast he
  by_contra h
  apply infinite_range_of_injective hi
  refine (cofinite_source hd hm).subset ?_
  rintro u ⟨n, rfl⟩ ⟨z, hz, he⟩
  exact h ⟨z, hz, n, he⟩

/-- Separate the three generic classes in residue characteristic three. -/
private theorem shifted_match (V : ValuationSubring ℂ) {z : (power 3).X} {i j : Fin 3}
    (h : PeriodMatch (values (origin.slot line 3) z i) (values (origin.slot line 3) z j)) :
    shift z i ∈ V ↔ shift z j ∈ V := by
  have : IsIntegrallyClosedIn V.toSubring ℂ := inferInstanceAs (IsIntegrallyClosedIn V ℂ)
  have e (b : ℂ) : b - 1728 ∈ V ↔ b ∈ V :=
    ⟨fun h => by simpa using V.toSubring.add_mem h (natCast_mem V.toSubring 1728),
      fun h => V.toSubring.sub_mem h (natCast_mem V.toSubring 1728)⟩
  rw [shift, shift, e, e]
  exact periodMatch_iff V.toSubring (coord_notMem _) (coord_notMem _) h

theorem ordinary_diagonal : (3457/2:ℂ) ∉ Andre.singular := by
  rw [Andre.singular_eq]
  rintro ⟨u, hu, he⟩
  have h : (3457/2:ℂ) ∈ O := he ▸ exceptional_integral_j hu
  exact integral_obstruction (a := 1) (b := 2) (by decide) (by decide)
    (O.sub_mem h (natCast_mem O 1728)) (by norm_num)

private theorem center_rank {x : (power 3).X} (hj : ∀ i, invariant x i = 3457/2) :
    (TriangleCusp.joint 3).V.pointOrbitRank x = 1 := by
  let u := values (origin.slot line 3) x
  have he : ∀ i, u i ∉ exceptional := by
    intro i hi
    apply ordinary_diagonal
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

end
end EndpointValues
end ZilberPink.Legendre.ModularValuation

/-!
## Testing the leading part along a sequence
-/

namespace ZilberPink.Legendre.ModularValuation.EndpointValues

open Set Coordinates Factors DisjointCusp TriangleCusp ModelObj Filter Function MvPolynomial IncidenceCount
open scoped Topology
noncomputable section

private abbrev edge := 𝓝[≠] (0:ℂ)

private theorem edge_id : Tendsto (fun t : ℂ => t) edge (𝓝 0) := nhdsWithin_le_nhds

private theorem edge_ne : ∀ᶠ t in edge, t ≠ 0 := self_mem_nhdsWithin

private theorem zero_of_sq {f : ℂ → ℂ} (h : Tendsto (fun t => (f t)^2) edge (𝓝 0)) :
    Tendsto f edge (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa [norm_pow, Real.sqrt_sq (norm_nonneg _)] using h.norm.sqrt

private theorem no_pure {q f g : ℂ → ℂ} {P : MvPolynomial (Fin 2) ℂ} {d : ℕ}
    (hd : P.totalDegree ≤ d) (hP : P.coeff (Finsupp.single 0 d) ≠ 0)
    (h : ∀ᶠ t in edge, eval ![f t, g t] P = 0) (hq : Tendsto q edge (𝓝 0))
    (hf : Tendsto (fun t => q t * f t) edge (𝓝 1))
    (hg : Tendsto (fun t => q t * g t) edge (𝓝 0)) : False := by
  classical
  let v : Fin 2 →₀ ℕ := Finsupp.single 0 d
  have hv : v ∈ P.support := mem_support_iff.mpr hP
  have ht (e) (he : e ∈ P.support) :
      Tendsto (fun t => q t ^ d * (P.coeff e * (f t ^ e 0 * g t ^ e 1))) edge
        (𝓝 (if e = v then P.coeff e else 0)) := by
    have hl := (le_totalDegree he).trans hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hl
    have hh := (((hq.pow (d - (e 0 + e 1))).mul (hf.pow (e 0))).mul (hg.pow (e 1))).const_mul (P.coeff e)
    have heq (t : ℂ) : q t ^ d * (P.coeff e * (f t ^ e 0 * g t ^ e 1)) =
        P.coeff e * (q t ^ (d - (e 0 + e 1)) * (q t * f t)^e 0 * (q t * g t)^e 1) := by
      conv_lhs => rw [←Nat.sub_add_cancel hl, pow_add, pow_add]
      rw [mul_pow, mul_pow]
      ring
    simp_rw [heq]
    by_cases hx : e = v
    · simpa [hx, v] using hh
    by_cases hn : e 1 ≠ 0
    · simpa [hx, zero_pow hn] using hh
    have hn' : d - (e 0 + e 1) ≠ 0 := by
      intro he'
      apply hx
      ext j
      fin_cases j <;> simp [v] <;> omega
    simpa [hx, zero_pow hn'] using hh
  have ha : Tendsto (fun t => q t ^ d * eval ![f t, g t] P) edge (𝓝 (P.coeff v)) := by
    simpa [eval_eq', Fin.prod_univ_two, Finset.mul_sum, hv] using tendsto_finsetSum P.support ht
  have hb : Tendsto (fun t => q t ^ d * eval ![f t, g t] P) edge (𝓝 0) :=
    tendsto_const_nhds.congr' (h.mono fun _ he => by simp only [he, mul_zero])
  exact hP (tendsto_nhds_unique ha hb)

variable {Y : Subvariety (power 3).X} {i j : Fin 3}

private theorem choose_source (hd : sdim Y = 1) (hm : AllMoving Y) {f : ℂ → ℂ} (hf : Injective f) :
    ∃ u : ℂ → (power 3).X, ∀ᶠ t in edge, u t ∈ (Y : Set (power 3).X) ∧ shift (u t) 0 = f t := by
  classical
  have hh : ∀ᶠ t in edge, ∃ x ∈ (Y : Set (power 3).X), shift x 0 = f t := by
    have he : ∀ᶠ t in edge, ¬¬∃ x ∈ (Y : Set (power 3).X), shift x 0 = f t :=
      nhdsNE_le_cofinite (0:ℂ) ((cofinite_source hd hm).preimage hf.injOn).compl_mem_cofinite
    exact he.mono (fun _ ht => not_not.mp ht)
  let u (t : ℂ) := if h : ∃ x ∈ (Y : Set (power 3).X), shift x 0 = f t
    then h.choose else Y.isIrreducible.nonempty.choose
  refine ⟨u, ?_⟩
  filter_upwards [hh] with t ht
  simp only [u, dif_pos ht]
  exact ht.choose_spec

end
end ZilberPink.Legendre.ModularValuation.EndpointValues

/-!
## An arithmetic curve for the single boundary point theorem

In the coordinates x, y, z obtained by subtracting 1728 from the
classical invariants, impose 8xy² = 8x² − 1 and 4(1−x)z² = (3−4x)x.
All three coordinates have poles over x = ∞. Over x = 0 the second
coordinate has a pole and the other two invariants tend to 1728.
-/

namespace ZilberPink.Legendre.ModularValuation

open private analytic_cut integral_obstruction from ZilberPink.Reciprocal.Example

namespace EndpointCurve

open Set Coordinates Factors DisjointCusp ModelObj
open TriangleCusp hiding shift
open EndpointValues (shift ordinary_diagonal)
noncomputable section

private abbrev A := power 3

def locus : Set (power 3).X :=
  {t | 8*shift t 0*(shift t 1)^2 = 8*(shift t 0)^2 - 1 ∧
    4*(1-shift t 0)*(shift t 2)^2 = (3-4*shift t 0)*shift t 0}

open MvPolynomial

private def leftCut : PrimeChart.Pol 3 :=
  8*(X 0-1728)*(X 1-1728)^2 - (8*(X 0-1728)^2 - 1)

private def rightCut : PrimeChart.Pol 3 :=
  4*(1-(X 0-1728))*(X 2-1728)^2 - (3-4*(X 0-1728))*(X 0-1728)

private theorem cuts_eq : locus = {x : A.X | eval (invariant x) leftCut = 0} ∩
    {x : A.X | eval (invariant x) rightCut = 0} := by
  ext x
  simp only [locus, shift, leftCut, rightCut, mem_inter_iff, mem_setOf_eq,
    map_sub, map_mul, map_pow, eval_X, map_one, map_ofNat, sub_eq_zero]

private theorem cuts_closed : IsClosed locus := by
  rw [cuts_eq]
  exact (HeckeExcess.closed_test leftCut).inter (HeckeExcess.closed_test rightCut)

private theorem cuts_defined : Chow.DefinedOverAlgebraics A.M.chow locus := by
  apply (DisjointCusp.stable 3).defined_of_mapsTo cuts_closed
  intro σ x hx
  simp only [locus, mem_setOf_eq, shift, invariant_act] at hx ⊢
  constructor
  · simpa only [map_sub, map_mul, map_pow, map_ofNat, map_one] using congrArg σ hx.1
  · simpa only [map_sub, map_mul, map_pow, map_ofNat, map_one] using congrArg σ hx.2

private theorem component_pos {Y : Subvariety A.X} (hY : Y ∈ maximalMembers (inside locus)) :
    0 < sdim Y := by
  letI := A.M.noetherian
  letI := A.M.t1
  obtain ⟨x, hx⟩ := Y.isIrreducible.nonempty
  have hp : ZilberPink.point x ≤ Y := singleton_subset_iff.mpr hx
  rcases hp.eq_or_lt with rfl | hl
  · obtain ⟨D, hD, hn, hs⟩ := exists_component_isolation cuts_closed hY
    have hxD : x ∉ D := fun h => hn (singleton_subset_iff.mpr h)
    have he : x ∈ locus := hY.1 hx
    rw [cuts_eq] at he
    have h := ProjectiveModel.sdim_le_of_isolated_cut (Y := whole A.X) (mem_univ x)
      (analytic_cut leftCut x) (analytic_cut rightCut x)
      ((A.M.near_of_isOpen hD.isOpen_compl hxD).mono fun y hy _ h₁ h₂ =>
        (hs (show y ∈ locus from cuts_eq.symm ▸
          ⟨(congrFun h₁ 0).trans he.1, (congrFun h₂ 0).trans he.2⟩)).resolve_right hy)
    rw [HeckeExcess.dimension_whole 3] at h
    omega
  exact lt_of_le_of_lt (Int.natCast_nonneg _) (sdim_strictMono A.smooth.1 hl)

private theorem finite_source (v : ℂ) : {x ∈ locus | shift x 0 = v}.Finite := by
  rcases {x ∈ locus | shift x 0 = v}.eq_empty_or_nonempty with he | ⟨x, hx, hv⟩
  · rw [he]; exact finite_empty
  have hn : shift x 0 ≠ 0 := by intro h; have := hx.1; norm_num [h] at this
  have hn' : shift x 0 ≠ 1 := by intro h; have := hx.2; norm_num [h] at this
  have hf := Set.Finite.pi' (fun j => EndpointValues.roots_finite ((shift x j)^2))
  apply (hf.biUnion (fun u _ => finite_invariants 3 (into u))).subset
  rintro y ⟨hy, hw⟩
  have he := hw.trans hv.symm
  refine mem_iUnion₂.mpr ⟨invariant y, ?_, rfl⟩
  intro j
  change (shift y j)^2 = (shift x j)^2
  fin_cases j
  · exact congrArg (fun u : ℂ => u^2) he
  · have hh := hy.1
    rw [he] at hh
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hn) (hh.trans hx.1.symm)
  have hh := hy.2
  rw [he] at hh
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hn'.symm)) (hh.trans hx.2.symm)

private theorem finite_other (p : Polynomial ℂ) (hp : p ≠ 0) :
    {x ∈ locus | p.eval (shift x 0) = 0}.Finite := by
  apply ((Polynomial.finite_setOf_isRoot hp).biUnion (fun u _ => finite_source u)).subset
  exact fun x h => mem_iUnion₂.mpr ⟨shift x 0, h.2, h.1, rfl⟩

private theorem finite_cut_slot (i : Fin 3) (v : ℂ) :
    {x ∈ locus | invariant x i = v}.Finite := by
  let a := Polynomial.C ((v-1728)^2)
  fin_cases i
  · exact (finite_source (v-1728)).subset fun x hx => ⟨hx.1, congrArg (fun t : ℂ => t-1728) hx.2⟩
  · let p := 8*Polynomial.X*a-(8*Polynomial.X^2-1)
    have hn : p ≠ 0 := by intro h; have := congrArg (Polynomial.eval 0) h; norm_num [p] at this
    apply (finite_other p hn).subset
    rintro x ⟨hx, hv⟩
    refine ⟨hx, ?_⟩
    simpa [p, a, shift, ←hv, sub_eq_zero] using hx.1
  let p := 4*(1-Polynomial.X)*a-(3-4*Polynomial.X)*Polynomial.X
  have hn : p ≠ 0 := by intro h; have := congrArg (Polynomial.eval 1) h; norm_num [p] at this
  apply (finite_other p hn).subset
  rintro x ⟨hx, hv⟩
  refine ⟨hx, ?_⟩
  simpa [p, a, shift, ←hv, sub_eq_zero] using hx.2

private theorem component_curve {Y : Subvariety A.X} (hY : Y ∈ maximalMembers (inside locus)) :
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

theorem exists_curve :
    ∃ (Y : Subvariety (power 3).X) (x : (power 3).X),
      sdim Y = 1 ∧ AllMoving Y ∧ Chow.DefinedOverAlgebraics (power 3).M.chow (Y : Set (power 3).X) ∧
      x ∈ (Y : Set (power 3).X) ∧ (∀ i, invariant x i = 3457/2) ∧ (Y : Set (power 3).X) ⊆ locus := by
  letI := A.M.noetherian
  letI := A.M.t1
  obtain ⟨y, hy, he, hh⟩ := exists_jInvariant (3457/2)
  let v := AffineLine.of (F := twice) y (by simp [twice, hy, he])
  let f (_ : Fin 3) (_ : origin.X) := v
  let x := select (S := origin) f id (Classical.arbitrary origin.X)
  have hx (i : Fin 3) : AffineLine.coord (origin.slot line 3 i x) = y :=
    congrFun (select_values (f := f) id (Classical.arbitrary origin.X)) i
  have hj (i : Fin 3) : invariant x i = 3457/2 := (congrArg jInvariant (hx i)).trans hh
  have hc : x ∈ locus := by norm_num [locus, shift, hj]
  obtain ⟨Y, hY, hxY⟩ := exists_maximal_inside cuts_closed (Z := ZilberPink.point x) (singleton_subset_iff.mpr hc)
  obtain ⟨hd, hm⟩ := component_curve hY
  exact ⟨Y, x, hd, hm, (DisjointCusp.stable 3).component_defined cuts_closed cuts_defined hY, hxY rfl, hj, hY.1⟩

open AffineLine Function CM

variable {Y : Subvariety (power 3).X}

private theorem mismatch (V : ValuationSubring ℂ) (h₃ : (3:ℂ) ∈ V.nonunits) {t : ℂ} (ht : t ∈ V.nonunits) :
    (∀ y z : ℂ, 8*t*y^2 = 8*t^2-1 → 4*(1-t)*z^2 = (3-4*t)*t → y ∉ V ∧ z ∈ V) ∧
    (∀ z : ℂ, 4*(1-(t+1))*z^2 = (3-4*(t+1))*(t+1) → z ∉ V) := by
  have h₀ := V.nonunits_subset ht
  have he {v : ℂ} (hv : v ∈ V.nonunits) : v-1 ∉ V.nonunits := by
    intro h
    have hh := V.nonunits.sub_mem hv h
    simp [V.mem_nonunits_iff_or, V.one_mem] at hh
  have hf {v : ℂ} (hv : v ∈ V.nonunits) : 1-v ≠ 0 ∧ (1-v)⁻¹ ∈ V := by
    have hh : 1-v ∉ V.nonunits := fun h => he hv (by simpa using V.nonunits.neg_mem h)
    rwa [V.mem_nonunits_iff_or, not_or, not_not] at hh
  let R := V.toSubring
  constructor
  · intro y z hy hz
    constructor
    · intro h
      apply he (v := 8*t^2)
      · rw [pow_two, ←mul_assoc]
        exact mul_nonunit V (R.mul_mem (natCast_mem R 8) h₀) ht
      rw [←hy, mul_right_comm]
      exact mul_nonunit V (R.mul_mem (natCast_mem R 8) (R.pow_mem h 2)) ht
    have h₄ : (4:ℂ)⁻¹ ∈ V := by
      have h := (hf (V.nonunits.neg_mem h₃)).2
      rwa [show 1 - -(3:ℂ) = 4 by norm_num] at h
    have hsq : z^2 ∈ V := by
      have hne : (4:ℂ)*(1-t) ≠ 0 := mul_ne_zero (by norm_num) (hf ht).1
      rw [show z^2 = (4*(1-t))⁻¹*((3-4*t)*t) by rw [←hz, ←mul_assoc, inv_mul_cancel₀ hne, one_mul],
        mul_inv_rev]
      exact R.mul_mem (R.mul_mem (hf ht).2 h₄) (R.mul_mem
        (R.sub_mem (natCast_mem R 3) (R.mul_mem (natCast_mem R 4) h₀)) h₀)
    by_contra h
    have hn : z ≠ 0 := fun hh => h (hh.symm ▸ V.zero_mem)
    apply h
    rw [show z = z^2*z⁻¹ by field_simp]
    exact R.mul_mem hsq ((V.mem_or_inv_mem z).resolve_left h)
  intro z hz h
  have hh : t+1 ≠ 0 ∧ (t+1)⁻¹ ∈ V := by simpa [add_comm] using hf (V.nonunits.neg_mem ht)
  apply he (mul_nonunit V (R.neg_mem (natCast_mem R 4)) ht)
  have heq : (-4:ℂ)*t - 1 = -(4*z^2*(t+1)⁻¹)*t := by
    field_simp [hh.1]
    linear_combination -hz
  rw [Nat.cast_ofNat, heq]
  exact mul_nonunit V (R.neg_mem (R.mul_mem (R.mul_mem (natCast_mem R 4) (R.pow_mem h 2)) hh.2)) ht

theorem ranks (hd : sdim Y = 1) (hm : AllMoving Y)
    {x : (power 3).X} (hx : x ∈ (Y : Set (power 3).X)) (hj : ∀ i, invariant x i = 3457/2)
    (hh : (Y : Set (power 3).X) ⊆ locus) :
    (TriangleCusp.joint 3).V.data.a Y = 3 ∧ (TriangleCusp.joint 3).V.pointOrbitRank x = 1 := by
  refine ⟨?_, EndpointValues.center_rank hj⟩
  obtain ⟨t, _, p, hr⟩ := (ordinary_decomposition 3).domain_pattern (origin.slot_regular line 3) Y
  have hf : Free (values (origin.slot line 3) t) := by
    constructor
    · intro i hi
      apply ordinary_diagonal
      rw [Andre.singular_eq]
      exact ⟨_, hi, (congrArg jInvariant (p.fixed i hi x hx)).symm.trans (hj i)⟩
    intro i j hn h
    have hinv : (3:ℂ)⁻¹ ∉ O.toSubring := fun h =>
      integral_obstruction (a := 1) (b := 3) (by decide) (by decide) h (by norm_num)
    obtain ⟨V, _, hv⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hinv
    have h₃ : (3:ℂ) ∈ V.nonunits := V.mem_nonunits_iff_or.mpr (.inr hv)
    have small (n : ℕ) : (n:ℂ)*3 ∈ V.nonunits := mul_nonunit V (natCast_mem V.toSubring n) h₃
    obtain ⟨y, hy, n, he⟩ := EndpointValues.progression hd hm 0
    obtain ⟨z, hz, m, he'⟩ := EndpointValues.progression hd hm 1
    rw [add_zero] at he
    have hy₀ : shift y 0 ∈ V := he.symm ▸ V.nonunits_subset (small n)
    have hz₀ : shift z 0 ∈ V := by rw [he']; exact V.toSubring.add_mem (V.nonunits_subset (small m)) V.one_mem
    obtain ⟨hy₁, hy₂⟩ := (mismatch V h₃ (he.symm ▸ small n)).1 _ _ (hh hy).1 (hh hy).2
    have hz₂ := (mismatch V h₃ (small m)).2 (shift z 2) (he' ▸ (hh hz).2)
    have ey := EndpointValues.shifted_match V (p.related hy h)
    have ez := EndpointValues.shifted_match V (p.related hz h)
    fin_cases i <;> fin_cases j
    · exact hn rfl
    · exact hy₁ (ey.mp hy₀)
    · exact hz₂ (ez.mp hz₀)
    · exact hy₁ (ey.mpr hy₀)
    · exact hn rfl
    · exact hy₁ (ey.mpr hy₂)
    · exact hz₂ (ez.mpr hz₀)
    · exact hy₁ (ey.mp hy₂)
    · exact hn rfl
  rw [hf.rank, Nat.card_fin] at hr
  exact hr

end
end EndpointCurve
end ZilberPink.Legendre.ModularValuation

/-!
## The solitary pole and the simultaneous pole

Over zero the shifted first and third invariants vanish while the
second tends to infinity. Over infinity all three grow, the first
faster than the others. No pair of projections can have a fiber
equation with only finite targets.
-/

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Factors DisjointCusp ModelObj Filter Function IncidenceCount
open TriangleCusp hiding shift
open EndpointValues (shift)

namespace EndpointCurve
open scoped Topology
noncomputable section

variable {Y : Subvariety (power 3).X}

private theorem tends_inf {f : ℂ → ℂ} (hn : ∀ᶠ t in EndpointValues.edge, f t ≠ 0)
    (hi : Tendsto (fun t => (f t)⁻¹) EndpointValues.edge (𝓝 0)) (a : ℂ) :
    Tendsto (fun t => ‖f t + a‖) EndpointValues.edge atTop := by
  have hu : Tendsto (fun t => (f t)⁻¹) EndpointValues.edge (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hi, hn.mono (fun _ h => inv_ne_zero h)⟩
  have hv := (tendsto_norm_cobounded_atTop.comp tendsto_inv₀_nhdsNE_zero).comp hu
  refine tendsto_atTop.mpr fun B => ?_
  filter_upwards [hv.eventually (eventually_ge_atTop (B+‖a‖))] with t ht
  simp only [Function.comp_apply, inv_inv] at ht
  have h := norm_sub_le (f t + a) a
  rw [add_sub_cancel_right] at h
  linarith only [ht, h]

private theorem shifted (p : ℂ → (power 3).X) (i : Fin 3) (t : ℂ) :
    invariant (p t) i = shift (p t) i + 1728 := (sub_add_cancel ..).symm

private theorem origin_limits (hd : sdim Y = 1) (hm : AllMoving Y) (hh : (Y : Set (power 3).X) ⊆ locus) :
    ∃ p : ℂ → (power 3).X, (∀ᶠ t in EndpointValues.edge, p t ∈ (Y : Set (power 3).X)) ∧
      Tendsto (fun t => ‖invariant (p t) 1‖) EndpointValues.edge atTop ∧
      Tendsto (fun t => invariant (p t) 0) EndpointValues.edge (𝓝 1728) ∧
      Tendsto (fun t => invariant (p t) 2) EndpointValues.edge (𝓝 1728) := by
  obtain ⟨p, hp⟩ := EndpointValues.choose_source hd hm (injective_id : Injective (id : ℂ → ℂ))
  let x := fun t => shift (p t) 0
  let y := fun t => shift (p t) 1
  let z := fun t => shift (p t) 2
  have hx : Tendsto x EndpointValues.edge (𝓝 0) := EndpointValues.edge_id.congr' (hp.mono fun _ h => h.2.symm)
  have he : ∀ᶠ t in EndpointValues.edge, 8*x t*(y t)^2 = 8*(x t)^2-1 ∧
      4*(1-x t)*(z t)^2 = (3-4*x t)*x t := hp.mono fun t h => hh h.1
  have h₁ : Tendsto (fun t => 8*(x t)^2-1) EndpointValues.edge (𝓝 (-1)) := by
    simpa using ((hx.pow 2).const_mul 8).sub_const 1
  have h₂ : Tendsto (fun t => 4*(1-x t)) EndpointValues.edge (𝓝 4) := by simpa using (hx.const_sub 1).const_mul 4
  have hn : ∀ᶠ t in EndpointValues.edge, y t ≠ 0 := by
    filter_upwards [he, h₁.eventually_ne (by norm_num : (-1:ℂ) ≠ 0)] with t ht hv h
    exact hv (by rw [←ht.1, h, zero_pow two_ne_zero, mul_zero])
  have hy : Tendsto (fun t => (y t)⁻¹) EndpointValues.edge (𝓝 0) := by
    apply EndpointValues.zero_of_sq
    have h := (hx.const_mul 8).div h₁ (by norm_num)
    simp only [mul_zero, zero_div] at h
    refine h.congr' ?_
    filter_upwards [he, hn, h₁.eventually_ne (by norm_num : (-1:ℂ) ≠ 0)] with t ht hny hn'
    change 8*x t/(8*(x t)^2-1) = ((y t)⁻¹)^2
    rw [inv_pow, ←one_div, div_eq_div_iff hn' (pow_ne_zero _ hny), one_mul]
    exact ht.1
  have hz : Tendsto z EndpointValues.edge (𝓝 0) := by
    apply EndpointValues.zero_of_sq
    have h := (((hx.const_mul 4).const_sub 3).mul hx).div h₂ (by norm_num)
    simp only [mul_zero, zero_div] at h
    refine h.congr' ?_
    filter_upwards [he, h₂.eventually_ne (by norm_num : (4:ℂ) ≠ 0)] with t ht hv
    apply (div_eq_iff hv).mpr
    exact ht.2.symm.trans (mul_comm ..)
  have hf (i : Fin 3) (h : Tendsto (fun t => shift (p t) i) EndpointValues.edge (𝓝 0)) :
      Tendsto (fun t => invariant (p t) i) EndpointValues.edge (𝓝 1728) := by
    simpa only [shifted, zero_add] using h.add_const 1728
  refine ⟨p, hp.mono (fun _ h => h.1), ?_, hf 0 hx, hf 2 hz⟩
  simpa only [shifted] using tends_inf hn hy 1728

theorem endpoint (hd : sdim Y = 1) (hm : AllMoving Y) (hh : (Y : Set (power 3).X) ⊆ locus) :
    BoundaryPoint Y 1 0 0 2 := by
  obtain ⟨p, hp, hi, hj, hv⟩ := origin_limits hd hm hh
  exact ⟨map p EndpointValues.edge, 1728, 1728, 1728, inferInstance, eventually_map.mpr hp,
    tendsto_map'_iff.mpr hi, tendsto_map'_iff.mpr hj, tendsto_map'_iff.mpr hj, tendsto_map'_iff.mpr hv,
    CM.PoleLimits.singular_integral EndpointValues.common_limit, .inl (.inl EndpointValues.common_limit)⟩

private def weight : Fin 3 → ℕ := ![2, 1, 1]

private theorem weight_pos (i : Fin 3) : 0 < weight i := by fin_cases i <;> decide
private theorem weight_cases {i j : Fin 3} (h : i ≠ j) :
    weight i < weight j ∨ weight j < weight i ∨ (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) := by
  fin_cases i <;> fin_cases j <;> simp [weight] at *

private theorem pole (hd : sdim Y = 1) (hm : AllMoving Y) (hh : (Y : Set (power 3).X) ⊆ locus) :
    ∃ p : ℂ → (power 3).X, (∀ᶠ t in EndpointValues.edge, p t ∈ (Y : Set (power 3).X)) ∧
      ∀ i, Tendsto (fun t => t^(weight i)*(shift (p t) i)^2) EndpointValues.edge (𝓝 1) := by
  obtain ⟨p, hp⟩ := EndpointValues.choose_source hd hm (inv_injective : Injective (fun t : ℂ => t⁻¹))
  let x := fun t => shift (p t) 0
  let y := fun t => shift (p t) 1
  let z := fun t => shift (p t) 2
  have he : ∀ᶠ t in EndpointValues.edge, t^2*(x t)^2=1 ∧ t*(y t)^2=1-t^2/8 ∧
      (1-t)*(t^1*(z t)^2)=1-3/4*t := by
    filter_upwards [hp, EndpointValues.edge_ne] with t ht hn
    obtain ⟨ha, hb⟩ := hh ht.1
    rw [ht.2] at ha hb
    field_simp at ha hb
    refine ⟨?_, ?_, ?_⟩
    · unfold x; rw [ht.2, ←mul_pow, mul_inv_cancel₀ hn, one_pow]
    · unfold y; linear_combination ha/8
    unfold z
    linear_combination -hb/4
  refine ⟨p, hp.mono (fun _ h => h.1), fun i => ?_⟩
  fin_cases i
  · exact tendsto_const_nhds.congr' (he.mono (fun _ h => h.1.symm))
  · have hu := ((EndpointValues.edge_id.pow 2).div_const 8).const_sub 1
    change Tendsto (fun t => t^1*(y t)^2) EndpointValues.edge (𝓝 1)
    simpa using hu.congr' (he.mono (fun _ h => h.2.1.symm))
  have hv : Tendsto (fun t : ℂ => 1-t) EndpointValues.edge (𝓝 1) := by simpa using EndpointValues.edge_id.const_sub 1
  have hu := ((EndpointValues.edge_id.const_mul (3/4)).const_sub 1).div hv one_ne_zero
  simp only [mul_zero, sub_zero, div_one] at hu
  refine hu.congr' ?_
  filter_upwards [he, hv.eventually_ne one_ne_zero] with t ht hn
  exact (div_eq_iff hn).mpr (ht.2.2.symm.trans (mul_comm ..))

private theorem rates {p : ℂ → (power 3).X}
    (h : ∀ i, Tendsto (fun t => t^(weight i)*(shift (p t) i)^2) EndpointValues.edge (𝓝 1)) :
    (∀ i, Tendsto (fun t => ‖invariant (p t) i‖) EndpointValues.edge atTop) ∧
    (∀ i j, weight j < weight i →
      Tendsto (fun t => (shift (p t) i)⁻¹*shift (p t) j) EndpointValues.edge (𝓝 0)) := by
  have he (i) : ∀ᶠ t in EndpointValues.edge, shift (p t) i ≠ 0 := by
    filter_upwards [(h i).eventually_ne one_ne_zero] with t ht hn
    exact ht (by rw [hn, zero_pow two_ne_zero, mul_zero])
  constructor
  · intro i
    simp only [shifted]
    apply tends_inf (he i) _ 1728
    apply EndpointValues.zero_of_sq
    have hu := (EndpointValues.edge_id.pow (weight i)).div (h i) one_ne_zero
    simp only [zero_pow (weight_pos i).ne', zero_div] at hu
    refine hu.congr' ?_
    filter_upwards [EndpointValues.edge_ne, he i] with t ht hn
    change t^(weight i) / (t^(weight i)*(shift (p t) i)^2) = ((shift (p t) i)⁻¹)^2
    field_simp
  intro i j hij
  apply EndpointValues.zero_of_sq
  have hu := ((EndpointValues.edge_id.pow (weight i-weight j)).mul (h j)).div (h i) one_ne_zero
  simp only [zero_pow (Nat.sub_ne_zero_of_lt hij), zero_mul, zero_div] at hu
  refine hu.congr' ?_
  filter_upwards [EndpointValues.edge_ne, he i] with t ht hn
  change t^(weight i-weight j)*(t^(weight j)*_) / _ = _
  rw [←mul_assoc, ←pow_add, Nat.sub_add_cancel hij.le]
  field_simp

open CM.PoleLimits MvPolynomial

private theorem inverse_limit {f : ℂ → ℂ} (h : Tendsto (fun t => ‖f t‖) EndpointValues.edge atTop) (a : ℂ) :
    (∀ᶠ t in EndpointValues.edge, f t ≠ a) ∧ Tendsto (fun t => (f t - a)⁻¹) EndpointValues.edge (𝓝 0) := by
  have ht : Tendsto (fun t => ‖f t-a‖) EndpointValues.edge atTop := by
    refine tendsto_atTop.mpr fun B => ?_
    filter_upwards [h.eventually (eventually_ge_atTop (B+‖a‖))] with t ht
    linarith only [ht, norm_sub_norm_le (f t) a]
  refine ⟨(ht.eventually (eventually_gt_atTop 0)).mono (fun _ h => sub_ne_zero.mp (norm_pos_iff.mp h)), ?_⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [comp_def, norm_inv] using tendsto_inv_atTop_zero.comp ht

private theorem no_fiber {f g : ℂ → ℂ} (hf : Tendsto (fun t => ‖f t‖) EndpointValues.edge atTop)
    (hg : Tendsto (fun t => ‖g t‖) EndpointValues.edge atTop) (F : Fiber)
    (h : ∀ᶠ t in EndpointValues.edge, F.On (f t) (g t)) : False := by
  obtain ⟨hx, hx'⟩ := inverse_limit hf 0
  obtain ⟨hy, hy'⟩ := inverse_limit hg 0
  simp only [sub_zero] at hx' hy'
  let Q := fun x : ℂ × ℂ => aeval ![x.1, (1:ℂ), x.2] F.Q
  have hQ : Continuous Q := by
    unfold Q
    simp only [aeval_def, eval₂_eq', Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    change Continuous (fun x : ℂ × ℂ => ∑ k ∈ F.Q.support, (↑(F.Q.coeff k):ℂ) *
      (x.1 ^ k 0 * (1:ℂ) ^ k 1 * x.2 ^ k 2))
    fun_prop
  let P := fun t : ℂ => ∏ i, (1-(g t)⁻¹*F.a i)
  have hp : Tendsto P EndpointValues.edge (𝓝 1) := by
    have hv (i : Fin F.m) : Tendsto (fun t => 1-(g t)⁻¹*F.a i) EndpointValues.edge (𝓝 1) := by
      simpa only [zero_mul, sub_zero] using (hy'.mul_const (F.a i)).const_sub 1
    simpa only [Finset.prod_const_one] using tendsto_finsetProd Finset.univ (fun i _ => hv i)
  have h₀ := hx'.mul ((hQ.tendsto _).comp (hx'.prodMk_nhds hy'))
  rw [zero_mul] at h₀
  apply (one_ne_zero : (1:ℂ) ≠ 0)
  apply tendsto_nhds_unique hp
  refine h₀.congr' ?_
  filter_upwards [h, hx, hy] with t ht hxt hyt
  have he := ht hxt (g t)⁻¹
  simp only [mul_sub, inv_mul_cancel₀ hyt] at he
  change (f t)⁻¹ * aeval ![(f t)⁻¹, 1, (g t)⁻¹] F.Q = P t
  rw [←he, ←mul_assoc, inv_mul_cancel₀ hxt, one_mul]

private theorem swap_pure {i j : Fin 3} (h : Plane.PurePowers (pairValues Y i j)) :
    Plane.PurePowers (pairValues Y j i) := by
  obtain ⟨P, d, hd, hP, h₀, h₁, ⟨v, hv⟩, he⟩ := h
  let e := Equiv.swap (0:Fin 2) 1
  have hc (r : Fin 2) : (rename e P).coeff (Finsupp.single (e r) d) = P.coeff (Finsupp.single r d) := by
    rw [←Finsupp.mapDomain_single, coeff_rename_mapDomain _ e.injective]
  have hr (x y : ℂ) : eval ![x, y] (rename e P) = eval ![y, x] P := by
    rw [eval_rename, show ![x, y] ∘ e = ![y, x] by ext t; fin_cases t <;> simp [e]]
  refine ⟨rename e P, d, hd, (totalDegree_rename_le _ _).trans hP, ?_, ?_, ⟨v, by rwa [hr]⟩, ?_⟩
  · simpa [e] using (hc 1).trans_ne h₁
  · simpa [e] using (hc 0).trans_ne h₀
  rintro x y ⟨p, hp, rfl, rfl⟩
  rw [hr]
  exact he _ _ ⟨p, hp, rfl, rfl⟩

/-- Every ordered projection has a simultaneous pole and fails
the pure-power and reciprocal-power tests. -/
theorem projections (hd : sdim Y = 1) (hm : AllMoving Y) (hh : (Y : Set (power 3).X) ⊆ locus)
    {i j : Fin 3} (hn : i ≠ j) :
    (¬∃ F : Fiber, ∀ x ∈ (Y : Set (power 3).X), F.On (invariant x i) (invariant x j)) ∧
      ¬Plane.PurePowers (pairValues Y i j) ∧ ¬Plane.ReciprocalPowers (pairValues Y i j) := by
  obtain ⟨p, hp, h⟩ := pole hd hm hh
  obtain ⟨hz, hs⟩ := rates h
  let q := fun i t => (shift (p t) i)⁻¹
  have hq (i) : Tendsto (q i) EndpointValues.edge (𝓝 0) := (inverse_limit (hz i) 1728).2
  have hq' (i) (a : ℂ) : Tendsto (fun t => q i t * (invariant (p t) i-a)) EndpointValues.edge (𝓝 1) := by
    have ht := ((hq i).mul_const (1728-a)).const_add 1
    rw [zero_mul, add_zero] at ht
    refine ht.congr' ?_
    filter_upwards [(inverse_limit (hz i) 1728).1] with t ht
    change 1 + (invariant (p t) i-1728)⁻¹*(1728-a) = (invariant (p t) i-1728)⁻¹*(invariant (p t) i-a)
    field_simp [sub_ne_zero.mpr ht]
    ring
  have pure (i j : Fin 3) (hij : weight j < weight i) : ¬Plane.PurePowers (pairValues Y i j) := by
    rintro ⟨P, d, _, hP, h₀, _, _, he⟩
    have hf := hq' i 0
    simp only [sub_zero] at hf
    refine EndpointValues.no_pure (g := fun t => invariant (p t) j) hP h₀ ?_ (hq i) hf ?_
    · exact hp.mono (fun t ht => he _ _ ⟨p t, ht, rfl, rfl⟩)
    have ht := (hs i j hij).add ((hq i).mul_const 1728)
    rw [zero_mul, add_zero] at ht
    simp only [shifted, mul_add]
    exact ht
  have h₁₂ : ¬Plane.PurePowers (pairValues Y 1 2) := by
    rintro ⟨P, d, _, hP, h₀, _, _, he⟩
    obtain ⟨u, hu, hx, _, hy⟩ := origin_limits hd hm hh
    obtain ⟨hn, hi⟩ := inverse_limit hx 0
    simp only [sub_zero] at hi
    refine EndpointValues.no_pure (f := fun t => invariant (u t) 1) (g := fun t => invariant (u t) 2)
      hP h₀ (hu.mono fun t ht => he _ _ ⟨u t, ht, rfl, rfl⟩) hi ?_ ?_
    · exact tendsto_const_nhds.congr' (hn.mono fun _ hn => (inv_mul_cancel₀ hn).symm)
    simpa only [zero_mul] using hi.mul hy
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨F, hF⟩
    exact no_fiber (hz i) (hz j) F (hp.mono fun t ht => hF _ ht)
  · rcases weight_cases hn with h | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fun he => pure j i h (swap_pure he)
    · exact pure i j h
    · exact h₁₂
    exact fun he => h₁₂ (swap_pure he)
  rintro ⟨a, P, d, _, hP, h₀, _, he⟩
  obtain ⟨ha, ha'⟩ := inverse_limit (hz j) a
  have hg := (hq i).mul ha'
  rw [zero_mul] at hg
  refine EndpointValues.no_pure hP h₀ ?_ (hq i) (hq' i 768) hg
  filter_upwards [hp, ha] with t ht hn
  exact he _ _ ⟨p t, ht, rfl, rfl⟩ hn

end
end EndpointCurve
end ZilberPink.Legendre.ModularValuation

/-!
## A nonempty example of the single boundary point theorem

All three invariants vary and the generic orbit rank is three.
The ordinary diagonal point has rank one. The auxiliary parameter
can be constructed using the branch over the first invariant 1728,
even though every ordered pair has a simultaneous pole elsewhere.
-/

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Factors DisjointCusp TriangleCusp ModelObj IncidenceCount Filter
open scoped Topology
noncomputable section

/-- A concrete arithmetic curve with a nonempty finite set of
excessive rank losses and finitely many optimal subvarieties. -/
theorem endpoint_example :
    let V := (TriangleCusp.joint 3).V
    ∃ (Y : Subvariety (power 3).X) (p : (power 3).X),
      sdim Y = 1 ∧ AllMoving Y ∧ Chow.DefinedOverAlgebraics (power 3).M.chow (Y : Set (power 3).X) ∧
      (∀ w ∈ (Y : Set (power 3).X),
        let x := invariant w 0 - 1728
        let y := invariant w 1 - 1728
        let z := invariant w 2 - 1728
        8*x*y^2 = 8*x^2-1 ∧ 4*(1-x)*z^2 = (3-4*x)*x) ∧
      (∃ l : Filter (power 3).X, l.NeBot ∧ (∀ᶠ w in l, w ∈ (Y : Set (power 3).X)) ∧
        Tendsto (fun w => invariant w 0) l (𝓝 1728) ∧
        Tendsto (fun w => ‖invariant w 1‖) l atTop ∧
        Tendsto (fun w => invariant w 2) l (𝓝 1728)) ∧
      (∀ i j : Fin 3, i ≠ j →
        (¬∃ F : CM.PoleLimits.Fiber, ∀ w ∈ (Y : Set (power 3).X), F.On (invariant w i) (invariant w j)) ∧
        ¬Plane.PurePowers (pairValues Y i j) ∧ ¬Plane.ReciprocalPowers (pairValues Y i j)) ∧
      (∀ i, invariant p i = 3457/2) ∧ V.data.a Y = 3 ∧ V.pointOrbitRank p = 1 ∧
      p ∈ DisjointCusp.below V Y ∧ (DisjointCusp.below V Y).Finite ∧
      (optima V.data.e (inside (Y : Set (power 3).X))).Finite := by
  intro V
  obtain ⟨Y, p, hd, hm, ha, hp, hj, hh⟩ := EndpointCurve.exists_curve
  obtain ⟨hY, h₁⟩ := EndpointCurve.ranks hd hm hp hj hh
  have he := EndpointCurve.endpoint hd hm hh
  have hf := he.finite_triple hd.le (by decide)
  refine ⟨Y, p, hd, hm, ha, hh, ?_, fun i j hn => EndpointCurve.projections hd hm hh hn,
    hj, hY, h₁, ⟨hp, ?_⟩, (curve_iff V Y hd.le).mp hf, hf⟩
  · obtain ⟨q, hq, h₁', h₀', h₂'⟩ := EndpointCurve.origin_limits hd hm hh
    exact ⟨map q (𝓝[≠] (0:ℂ)), inferInstance, eventually_map.mpr hq,
      tendsto_map'_iff.mpr h₀', tendsto_map'_iff.mpr h₁', tendsto_map'_iff.mpr h₂'⟩
  change V.pointOrbitRank p < V.data.e Y
  rw [Variation.source_defect_sdim, hd, show V.data.a Y = 3 from hY, show V.pointOrbitRank p = 1 from h₁]
  norm_num

end
end ZilberPink.Legendre.ModularValuation
