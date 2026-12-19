import ZilberPink.LegendreDeltaObstruction
import ZilberPink.LegendreDeltaIntegral
import ZilberPink.LegendreArithmeticFiniteness

/-!
# Arithmetic curves of domain dimension two with no simultaneous quadratic periods
-/

namespace ZilberPink.Legendre.PeriodSquare.AffineGraph

open Set Coordinates AffineLine
noncomputable section

variable {a : ℂ} (ha : a ≠ 0) (b : ℂ) (h : Obstruction a b)
include h

theorem simultaneous_eq_empty : (curve ha b : Set Plane) ∩ PeriodSquare.simultaneous = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro u ⟨hu,hx,hy⟩
  exact h.not_joint_integral hx.1 hx.2.1 hy.1 hy.2.1 ((mem_curve ha b u).mp hu)
    (exceptional_integral_j hx) (exceptional_integral_j hy)

theorem optima_eq_singleton : optima PeriodSquare.pair.data.e (inside (curve ha b : Set Plane)) = {curve ha b} := by
  ext Z
  rw [mem_singleton_iff]
  constructor
  · intro hZ
    by_contra hn
    obtain ⟨_,_,u,hu,_⟩ := proper_optimum_iff.mp ⟨hZ,hn⟩
    rw [simultaneous_eq_empty ha b h] at hu
    exact hu
  rintro rfl
  exact ⟨Subset.rfl,fun Y hY hlt => (hlt.not_ge hY).elim⟩

theorem arithmetic_curve (h₁ : IsAlgebraic ℚ a) (h₂ : IsAlgebraic ℚ b) :
    let C := curve ha b
    Chow.DefinedOverAlgebraics M.chow C ∧ sdim C = 1 ∧ PeriodSquare.pair.data.p C = 1 ∧
      PeriodSquare.pair.data.a C = 2 ∧ (C : Set Plane) ∩ PeriodSquare.simultaneous = ∅ := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (Space (poles a b)))
  obtain ⟨_,hp,hd⟩ := ranks ha b h.distinct_branches x
  exact ⟨defined_curve ha b h₁ h₂,dim_curve ha b,hp,hd,simultaneous_eq_empty ha b h⟩

theorem parameter_locus : Parameter.simultaneous (left b) (right ha b) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro u hu
  have ht : toSquare ha b u ∈ (curve ha b : Set Plane) ∩ PeriodSquare.simultaneous :=
    ⟨(mem_curve ha b _).mpr rfl,hu⟩
  rw [simultaneous_eq_empty ha b h] at ht
  exact ht

theorem numerical_locus : locus (system ha b).data.numerical = ∅ := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (Space (poles a b)))
  have hd := (ranks ha b h.distinct_branches x).2.2
  rw [curve,← (PeriodSquare.pair.pullback_ranks (regular ha b) smooth_plane _).2,pullback_eq] at hd
  exact ((left b).numerical_locus_pair (right ha b) hd).trans (parameter_locus ha b h)

include ha in
/-- Closed input finiteness on arbitrary smooth sources mapping into the graph. -/
theorem finiteOptima_of_map {T : ModelObj} {f : T.X → Plane} (hf : T.M.RegularInCharts M f)
    (he : ∀ x, coord (f x).snd = a * coord (f x).fst + b) :
    (PeriodSquare.pair.pullback hf).FiniteOptima := by
  apply finiteOptima_in_curve hf (dim_curve ha b).le (fun x => (mem_curve ha b _).mpr (he x))
  intro _
  rw [simultaneous_eq_empty ha b h]
  exact finite_empty

theorem pullbackZilberPink : Variation.PullbackZilberPink (A := Parameter.lineBase (poles a b)) (system ha b) := by
  apply (Variation.pullbackZilberPink_iff (A := Parameter.lineBase (poles a b)) _).mpr
  rw [← pullback_eq]
  exact finiteOptima_of_map ha b h (T := Parameter.lineBase (poles a b)) (regular ha b) (fun _ => rfl)

theorem finite_union {z : Space (poles a b)} {Γ : Subgroup (RationalChange 4)}
    (hΓ : (system ha b).monodromyGroup z ≤ Γ) (hl : (system ha b).DomainLevel (smooth _) z Γ) :
    FiniteUnion ((system ha b).atypicalBySheaf (smooth _) hΓ hl) := by
  rw [Variation.atypicalBySheaf_eq]
  have hf (x : Space (poles a b)) : (left b).f x = 1*coord x+0 := by simp [left,parameter,first]
  have hg (x : Space (poles a b)) : (right ha b).f x = a*coord x+b := rfl
  apply (Parameter.finite_affine_pair_iff one_ne_zero hf ha hg hΓ hl).mpr
  right
  rw [parameter_locus ha b h]
  exact finite_empty

omit h in
/-- A specific rational example on the line with parameter pair (x,x+1/3). -/
theorem translated_third :
    let C := curve one_ne_zero (1/3)
    Chow.DefinedOverAlgebraics M.chow C ∧ sdim C = 1 ∧ PeriodSquare.pair.data.p C = 1 ∧
      PeriodSquare.pair.data.a C = 2 ∧ (C : Set Plane) ∩ PeriodSquare.simultaneous = ∅ := by
  apply arithmetic_curve one_ne_zero (1/3) obstruction_third isAlgebraic_one
  simpa using (isAlgebraic_algebraMap (A := ℂ) (1/3:ℚ))

end
end ZilberPink.Legendre.PeriodSquare.AffineGraph
