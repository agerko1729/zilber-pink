import ZilberPink.CMShifted
import ZilberPink.LegendreArithmeticFiniteness
import ZilberPink.LegendreDeltaLines

/-!
# Finiteness and arithmetic estimates on the original shifted pair
-/

namespace ZilberPink.Legendre

open Function Set Coordinates AffineLine
noncomputable section

theorem simultaneousQuadratic_eq : simultaneousQuadratic = Parameter.simultaneous first second := by
  ext x
  exact (first.directSum_zero_iff second (first.charts.covers x) (second.charts.covers x)).symm.trans
    (first.rank_zero_pair second x)

theorem finite_simultaneousQuadratic : simultaneousQuadratic.Finite := by
  rw [simultaneousQuadratic_eq]
  let f := fun x : Space triple => (first.f x,second.f x)
  have hi : Injective f := by
    intro x y he
    have h := congrArg Prod.fst he
    change coord x - 0 = coord y - 0 at h
    exact coord_injective (sub_left_inj.mp h)
  apply (finite_shifted.preimage hi.injOn).subset
  intro x hx
  exact ⟨hx.1,hx.2,by change coord x - 1 = coord x - 0 - 1; rw [sub_zero]⟩

theorem pair_point_tests :
    pair.HasPointJetBounds ∧ pair.NumericalHeightBound ∧ base.NumericalBoundaryComparison pair :=
  pair_tests_iff_finite.mpr finite_simultaneousQuadratic

theorem pair_moving_tests {z : Space triple} (D : pair.MonodromySplit (smooth triple) z) :
    D.moving.variation.HasPointJetBounds ∧ D.moving.variation.NumericalHeightBound ∧
      base.NumericalBoundaryComparison D.moving.variation :=
  (Parameter.moving_tests_iff_finite first_ends second_ends first_loop second_loop D algebraic_triple).mpr
    (simultaneousQuadratic_eq ▸ finite_simultaneousQuadratic)

theorem pair_finiteOptima : pair.FiniteOptima :=
  ModelObj.finiteOptima_of_point_jets (B := base) stable (sdim_whole triple).le
    pair_point_tests.1 pair_point_tests.2.1 pair_point_tests.2.2

theorem pair_pullbackZilberPink : Variation.PullbackZilberPink (A := base) pair :=
  (Variation.pullbackZilberPink_iff (A := base) pair).mpr pair_finiteOptima

theorem pair_finite_union {z : Space triple} {Γ : Subgroup (RationalChange 4)}
    (hΓ : pair.monodromyGroup z ≤ Γ) (hl : pair.DomainLevel (smooth triple) z Γ) :
    FiniteUnion (pair.atypicalBySheaf (smooth triple) hΓ hl) := by
  rw [pair.atypicalBySheaf_eq,pair_finite_iff hΓ hl,← simultaneousQuadratic_eq]
  exact finite_simultaneousQuadratic

namespace PeriodSquare.AffineGraph

theorem finite_minus_one : ((curve one_ne_zero (-1) : Set Plane) ∩ PeriodSquare.simultaneous).Finite := by
  let f := fun x : Plane => (coord x.fst,coord x.snd)
  have hi : Injective f := fun _ _ he => ProjectiveModel.Product.ext
    (coord_injective (congrArg Prod.fst he)) (coord_injective (congrArg Prod.snd he))
  apply (finite_shifted.preimage hi.injOn).subset
  rintro x ⟨hx,hy,hz⟩
  have ht := (mem_curve one_ne_zero (-1) x).mp hx
  exact ⟨hy,hz,by simpa only [f,one_mul,sub_eq_add_neg] using ht⟩

theorem finiteOptima_minus_one {T : ModelObj} {f : T.X → Plane} (hf : T.M.RegularInCharts M f)
    (he : ∀ x, coord (f x).snd = coord (f x).fst - 1) : (PeriodSquare.pair.pullback hf).FiniteOptima := by
  apply finiteOptima_in_curve hf (dim_curve one_ne_zero (-1)).le _ (fun _ => finite_minus_one)
  intro u
  apply (mem_curve one_ne_zero (-1) _).mpr
  simpa only [one_mul,sub_eq_add_neg] using he u

end PeriodSquare.AffineGraph
end
end ZilberPink.Legendre
