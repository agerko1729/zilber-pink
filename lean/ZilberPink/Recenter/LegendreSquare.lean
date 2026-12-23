import ZilberPink.Recenter.Projectors
import ZilberPink.RationalCurves.Adjoint

/-!
# A joint rank drop on the Legendre square

Pull the moving adjoint of the Legendre family back by the two
coordinate projections. The joint orbit has generic dimension two.
Along the diagonal its dimension is at most one.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter.LegendreSquare
open AffineLine Legendre Set Function WeightedVariation SpinSweep
noncomputable section

def polynomial : PrimeChart.Pol 2 :=
  ∏ i : Fin 2, MvPolynomial.X i * (1 - MvPolynomial.X i)

theorem valid (b : Vec 2) : MvPolynomial.eval b polynomial ≠ 0 ↔ ∀ i, b i ∉ twice := by
  rw [polynomial, map_prod, Finset.prod_ne_zero_iff]
  simp [twice, sub_eq_zero]
  simp only [eq_comm]

theorem nonzero : polynomial ≠ 0 := by
  have h := (valid (fun _ => 2)).mpr (by norm_num [twice])
  exact fun he => h (by rw [he, map_zero])

theorem algebraic : PrimeChart.ArithmeticProjection.Algebraic polynomial := by
  let q : MvPolynomial (Fin 2) (algebraicClosure ℚ ℂ) := ∏ i, MvPolynomial.X i * (1 - MvPolynomial.X i)
  have he : polynomial = q.map (algebraMap (algebraicClosure ℚ ℂ) ℂ) := by
    simp only [polynomial, q, map_prod, map_mul, map_sub, map_one, MvPolynomial.map_X]
  intro e
  rw [he, MvPolynomial.coeff_map]
  exact (mem_algebraicClosure_iff'.mp (q.coeff e).property).isAlgebraic

abbrev base := AffinePrincipal.obj polynomial nonzero
def slot (i : Fin 2) (b : base.X) : Space twice :=
  of ((AffinePrincipal.back polynomial b).val i) ((valid _).mp (AffinePrincipal.back polynomial b).property i)

theorem slot_regular (i : Fin 2) : base.M.RegularInCharts (model twice) (slot i) := by
  change (AffinePrincipal.model polynomial).RegularInCharts (model twice) (slot i)
  refine fun _ => ⟨univ, 0, 0, ![1, MvPolynomial.X i.succ], fun _ => 1, isOpen_univ, mem_univ _,
    fun z _ => ⟨AffinePrincipal.nonzero _ z, one_ne_zero, ?_⟩⟩
  change ∀ m : Fin 2, _
  intro m
  rw [chart_zero]
  fin_cases m
  · simp
  change MvPolynomial.eval _ 1 ≠ 0 ∧ (AffinePrincipal.model polynomial).chart 0 z i.succ =
    MvPolynomial.eval _ (MvPolynomial.X _) / MvPolynomial.eval _ 1
  simp

def put (a : Fin 2 → Space twice) : base.X :=
  AffinePrincipal.into polynomial ⟨coord ∘ a, (valid _).mpr (fun i => coord_notMem (a i))⟩

@[simp] theorem slot_put (a : Fin 2 → Space twice) (i : Fin 2) : slot i (put a) = a i := by
  apply coord_injective
  change (AffinePrincipal.back polynomial (put a)).val i = _
  rw [put, AffinePrincipal.back_into]
  rfl

private theorem positive : 0 < usual.variation.data.p (whole (Space twice)) := by rw [usual_period]; decide

def split := Classical.choice (usual.variation.exists_monodromySplit_smooth (smooth twice)
  (of 2 (F := twice) (by norm_num [twice])))

def moving := split.moving.weighted
def summand (i : Fin 2) := pullback (slot_regular i) moving
def systems := [summand 0, summand 1]

theorem admissible (i : Fin 2) : (summand i).r = 3 ∧ 0 < (summand i).V.data.p (whole base.X) := by
  obtain ⟨V, hw, he, _⟩ := Fuchsian.SpinSquare.elliptic_split (S := Factors.line) split positive
  refine ⟨congrArg WeightedVariation.r he, ?_⟩
  have h : Surjective (slot i) := fun x => ⟨put (fun _ => x), slot_put _ _⟩
  change 0 < (moving.V.pullback (slot_regular i)).data.p _
  rw [moving.V.pullback_period _ (smooth twice), (slot_regular i).imageClosure_whole h.denseRange]
  exact (IrreducibleFactors.factor_of_two (B := Factors.line) split positive).positive

private def elliptic (i : Fin 2) := pullback (slot_regular i) usual.variation.asWeighted

private theorem preserves (i : Fin 2) : Preserves (B := base) (elliptic i) (summand i) := by
  have h : Preserves (B := Factors.line) usual.variation.asWeighted moving :=
    Preserves.moving (B := Factors.line) (U := usual.variation.asWeighted) split (by
      change usual.variation.data.a (whole (Space twice)) ≤ usual.variation.data.p (whole (Space twice))
      rw [usual_domain, usual_period])
  refine ⟨h.represents.pullback (slot_regular i), fun Y => ?_⟩
  exact ((usual.variation.pullback_ranks (slot_regular i) (smooth twice) Y).2.trans (h.orbit _)).trans
    (moving.V.pullback_ranks (slot_regular i) (smooth twice) Y).2.symm

private def param (i : Fin 2) : Parameter base.M where
  f := usual.f ∘ slot i
  nonzero _ := usual.nonzero _
  ne_one _ := usual.ne_one _
  continuous := usual.continuous.comp (slot_regular i).onPoints.continuous
  analytic d _ hg := usual.analytic d _ ((slot_regular i).preservesPlots hg)

theorem point_rank (x : base.X) :
    (sum systems).V.pointOrbitRank x = pairRank (coord (slot 0 x)) (coord (slot 1 x)) := by
  rw [systems, WeightedVariation.sum, sum_singleton, ← ((preserves 0).plus (preserves 1)).point_eq x]
  change ((param 0).variation.directSum (param 1).variation rfl).pointOrbitRank x = _
  rw [Parameter.pairRank_eq]
  simp only [param, comp_apply, usual, shifted, sub_zero]

theorem generic_rank : (sum systems).V.data.a (whole base.X) = 2 := by
  have hg := (sum systems).V.domain_isGreatest (whole base.X)
  apply le_antisymm
  · obtain ⟨x, _, hx⟩ := hg.1
    rw [← hx, point_rank, pairRank]
    split_ifs <;> omega
  obtain ⟨y, _, hy⟩ := (PeriodSquare.pair.domain_isGreatest (whole PeriodSquare.Plane)).1
  rw [PeriodSquare.domain, PeriodSquare.pointRank_eq] at hy
  have hh := hg.2 ⟨put ![y.fst, y.snd], mem_univ _, rfl⟩
  simpa only [point_rank, slot_put, Matrix.cons_val_zero, Matrix.cons_val_one, hy] using hh

/-- The dimension on the diagonal falls to one, or to zero at a CM parameter. -/
theorem diagonal_rank {x : base.X} (hx : slot 0 x = slot 1 x) :
    (sum systems).V.pointOrbitRank x ≤ 1 := by
  have h : PeriodMatch (coord (slot 0 x)) (coord (slot 0 x)) := Factors.Related.refl _
  simp only [point_rank, ← hx, pairRank, h, or_true, if_true]
  split_ifs <;> omega

theorem regular_projector {m : ℕ} {x : base.X} (L : base.M.ImmersedPlot (whole base.X) x m) :
    ∃ E : (sum systems).V.ArithmeticPatch L, E.i = x ∧
      NearNormalizing (B := base) (AffinePrincipal.stable polynomial algebraic nonzero) E ∧
      ∀ P : ProjectiveModel.FieldProjection (AffinePrincipal.stable polynomial algebraic nonzero) L,
        CovariantRow.Regular P.C ((E.projectorPatch (B := base)).transported P
          ((sum systems).V.gradingVector x)) := by
  apply regular_projector_sum nonzero algebraic L systems
  intro U hU
  simp only [systems, List.mem_cons, List.not_mem_nil, or_false] at hU
  rcases hU with rfl | rfl <;> apply admissible

/-- The diagonal contains rank-one points whose arithmetic envelope
has positive local dimension. -/
theorem exists_diagonal :
    ∃ (x : base.X) (m : ℕ) (L : base.M.ImmersedPlot (whole base.X) x m)
      (P : ProjectiveModel.FieldProjection (AffinePrincipal.stable polynomial algebraic nonzero) L),
      slot 0 x = slot 1 x ∧ (sum systems).V.pointOrbitRank x = 1 ∧ 0 < P.d := by
  obtain ⟨z, hz, ha⟩ : ∃ z : ℂ, z ∉ twice ∧ ¬ IsAlgebraic ℚ z := by
    by_contra! hn
    have hc : (univ : Set ℂ).Countable := by
      apply (twice.finite_toSet.countable.union (Algebraic.countable ℚ ℂ)).mono
      intro z _
      by_cases h : z ∈ twice
      · exact Or.inl h
      exact Or.inr (hn z h)
    exact Set.not_countable_univ (α := ℝ) (hc.preimage Complex.ofReal_injective)
  let x := put (fun _ => of z hz)
  obtain ⟨L⟩ := base.smooth.2.immersedPlot x
  let hb := AffinePrincipal.stable polynomial algebraic nonzero
  obtain ⟨P⟩ := hb.exists_fieldProjection L
  refine ⟨x, _, L, P, by simp [x], ?_, ?_⟩
  · have he : z ∉ exceptional := fun ht => ha (exceptional_algebraic ht)
    have h : PeriodMatch z z := Factors.Related.refl _
    rw [point_rank, show slot 0 x = of z hz from slot_put _ _, show slot 1 x = of z hz from slot_put _ _]
    change pairRank z z = 1
    simp [pairRank, he, h]
  by_contra! h
  have hf : Subsingleton (Vec P.d) := by rw [Nat.le_zero.mp h]; infer_instance
  obtain ⟨y, hy, hy', hs⟩ := mem_closure_iff_nhds.mp (Specialization.algebraic_dense _) _ P.C.recover
  have he : y = base.M.chart L.j x := (hy hs).symm.trans
    ((congrArg P.C.g (@Subsingleton.elim _ hf _ 0)).trans P.C.center)
  have hj : base.M.rep x L.j ≠ 0 := by simpa only [L.center] using L.chart.self_of_nhds
  have hx := base.M.algebraicPoint_of_chart hj (he ▸ hy')
  have ht := hb.chart_algebraic hx (AffinePrincipal.nonzero polynomial x) (0 : Fin 2).succ
  change IsAlgebraic ℚ (coord (slot 0 x)) at ht
  rw [show slot 0 x = of z hz from slot_put _ _] at ht
  exact ha ht

end
end ZilberPink.Coordinates.FlagJets.Recenter.LegendreSquare
