import ZilberPink.CuspGeneralSpecialize
import ZilberPink.CuspBranchesConclusion

/-!
# Finiteness for oblique branches of arbitrary nonzero complex slopes
-/

namespace ZilberPink.Legendre.PeriodSquare

open Coordinates AffineLine CM Function Set CuspBranches
noncomputable section

variable {C : Subvariety Plane}

variable {I : Type} [Fintype I] {d e : I → ℕ} {u : I → ℂ} {P Q : Polynomial ℂ} {R : AtInfinity.Bivar}

theorem finite_simultaneous_of_cusp_equation (h : CuspGeneral.Admissible d e u P Q R)
    (hr : ∀ z ∈ (C : Set Plane) ∩ simultaneous,
      AtInfinity.value (relation d e u P Q R) (jInvariant (coord z.fst)) (jInvariant (coord z.snd)) = 0)
    (hc : sdim C ≤ 1) (ha : pair.data.a C = 2) : ((C : Set Plane) ∩ simultaneous).Finite := by
  obtain ⟨b,hb⟩ := h.controlled
  exact (finite_controlled hc ha b).subset fun z hz => ⟨hz,hb _ hz.2.1 _ hz.2.2 (hr z hz)⟩

theorem finite_optima_of_cusp_equation (h : CuspGeneral.Admissible d e u P Q R)
    (hr : ∀ z ∈ (C : Set Plane) ∩ simultaneous,
      AtInfinity.value (relation d e u P Q R) (jInvariant (coord z.fst)) (jInvariant (coord z.snd)) = 0) :
    (optima pair.data.e (inside (C : Set Plane))).Finite :=
  (finite_optima_iff C).mpr (finite_simultaneous_of_cusp_equation h hr)

variable {T : ModelObj} {f : T.X → Plane} (hf : T.M.RegularInCharts M f)

theorem finiteOptima_of_cusp_equation (h : CuspGeneral.Admissible d e u P Q R)
    (hr : ∀ t, AtInfinity.value (relation d e u P Q R) (jInvariant (coord (f t).fst)) (jInvariant (coord (f t).snd)) = 0) :
    (pair.pullback hf).FiniteOptima := by
  let H := relation d e u P Q R
  have hh : ∀ z ∈ (hf.imageClosure (whole T.X) : Set Plane),
      AtInfinity.value H (jInvariant (coords z 0)) (jInvariant (coords z 1)) = 0 :=
    closure_minimal (image_subset_iff.mpr (fun t _ => hr t)) (closed_j_relation H 0 1)
  exact finiteOptima_map hf fun _ hc => finite_simultaneous_of_cusp_equation h (fun z hz => hh z (hc hz.1))

theorem zilberPink_of_cusp_equation (h : CuspGeneral.Admissible d e u P Q R)
    (hr : ∀ t, let x := jInvariant (coord (f t).fst); let y := jInvariant (coord (f t).snd)
      P.eval x * Q.eval y * (∏ i, (x^d i - u i*y^e i)) = AtInfinity.value R x y) :
    (pair.pullback hf).PullbackZilberPink := by
  apply ((pair.pullback hf).pullbackZilberPink_iff).mpr
  apply finiteOptima_of_cusp_equation hf h
  intro t
  rw [value_relation,sub_eq_zero]
  exact hr t

end
end ZilberPink.Legendre.PeriodSquare
