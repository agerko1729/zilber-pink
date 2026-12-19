import ZilberPink.LegendreReciprocalLocus
import ZilberPink.CMReciprocal

/-!
# Finiteness for the nonempty reciprocal Legendre example
-/

namespace ZilberPink.Legendre.Reciprocal

open Set Function Coordinates AffineLine
noncomputable section

theorem finite_simultaneous : simultaneous.Finite := by
  let f : Line → ℂ × ℂ := fun t => (coord t,F (coord t))
  have hi : Injective f := fun _ _ h => coord_injective (congrArg Prod.fst h)
  have hf := finite_reciprocal (by norm_num : (1728:ℂ)^2 ≠ 0)
  exact (hf.preimage hi.injOn).subset fun x hx => ⟨hx.1,hx.2,j_product (coord_notMem x)⟩

theorem finite_curve : ((curve : Set PeriodSquare.Plane) ∩ PeriodSquare.simultaneous).Finite := by
  rw [← image_simultaneous]
  exact finite_simultaneous.image _

theorem arithmetic_curve :
    Chow.DefinedOverAlgebraics PeriodSquare.M.chow curve ∧ sdim curve = 1 ∧
    PeriodSquare.pair.data.p curve = 1 ∧ PeriodSquare.pair.data.a curve = 2 ∧
    ((curve : Set PeriodSquare.Plane) ∩ PeriodSquare.simultaneous).Finite ∧
    ∃ x ∈ (curve : Set PeriodSquare.Plane) ∩ PeriodSquare.simultaneous,
      ∃ y ∈ (curve : Set PeriodSquare.Plane) ∩ PeriodSquare.simultaneous, x ≠ y := by
  refine ⟨defined_curve,dim_curve,curve_ranks.1,curve_ranks.2,finite_curve,?_⟩
  rw [← image_simultaneous]
  obtain ⟨x,hx,y,hy,he⟩ := two_simultaneous
  exact ⟨toSquare x,⟨x,hx,rfl⟩,toSquare y,⟨y,hy,rfl⟩,fun h => he (injective h)⟩

theorem finite_optima : (optima PeriodSquare.pair.data.e (inside (curve : Set PeriodSquare.Plane))).Finite :=
  (PeriodSquare.finite_optima_iff _).mpr fun _ _ => finite_curve

theorem finiteOptima_of_map {T : ModelObj} {f : T.X → PeriodSquare.Plane}
    (hf : T.M.RegularInCharts PeriodSquare.M f)
    (he : ∀ x, coord (f x).snd * (coord (f x).fst+1) = 2*coord (f x).fst-1) :
    (PeriodSquare.pair.pullback hf).FiniteOptima := by
  have h (t : T.X) : f t ∈ (curve : Set PeriodSquare.Plane) := by
    rw [curve_eq_range,graph_range]
    exact he t
  exact PeriodSquare.finiteOptima_in_curve hf dim_curve.le h (fun _ => finite_curve)

theorem finiteOptima : system.FiniteOptima := by
  rw [← pullback_eq]
  apply PeriodSquare.finiteOptima_in_curve (T := base) regular dim_curve.le _ (fun _ => finite_curve)
  intro x
  rw [curve_eq_range]
  exact mem_range_self x

theorem pullbackZilberPink : Variation.PullbackZilberPink (A := base) system :=
  (Variation.pullbackZilberPink_iff (A := base) system).mpr finiteOptima

variable {z : Line} {Γ : Subgroup (RationalChange 4)}
    (hΓ : system.monodromyGroup z ≤ Γ) (hl : system.DomainLevel (smooth _) z Γ)

theorem finite_union : FiniteUnion (system.atypicalBySheaf (smooth _) hΓ hl) := by
  rw [system.atypicalBySheaf_eq]
  exact (left.finite_pair_iff right (ranks z).2.2 (ranks z).2.1 hΓ hl).mpr finite_simultaneous

end
end ZilberPink.Legendre.Reciprocal
