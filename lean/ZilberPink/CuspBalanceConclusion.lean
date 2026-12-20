import ZilberPink.CuspBalanceMonic
import ZilberPink.CuspBalanceCurve

/-!
# Finiteness on curves balanced at the modular cusp

Monic polynomials of any two positive degrees may be equated. Their
coefficients may be complex. The rank-two condition is only needed
for finiteness of the set of CM pairs on an irreducible curve. For
optima and the atypical-locus conclusion the rank need not be specified.
-/

namespace ZilberPink.Legendre.PeriodSquare

open Coordinates AffineLine CM Function Set CuspBalance
noncomputable section

variable {d e : ℕ} {C : Subvariety Plane} {R : AtInfinity.Bivar}

theorem finite_simultaneous_of_balance {F : ℂ → ℂ → Prop} (h : StableBalance d e F) (hd : 0 < d) (he : 0 < e)
    (hF : ∀ z ∈ (C : Set Plane) ∩ simultaneous, F (jInvariant (coord z.fst)) (jInvariant (coord z.snd)))
    (hc : sdim C ≤ 1) (ha : pair.data.a C = 2) : ((C : Set Plane) ∩ simultaneous).Finite :=
  finite_simultaneous_of_off_match (by positivity : 0 < 4*d*e) (h.finite_off_match hd he) hF hc ha

theorem finite_optima_of_balance {F : ℂ → ℂ → Prop} (h : StableBalance d e F) (hd : 0 < d) (he : 0 < e)
    (hF : ∀ z ∈ (C : Set Plane) ∩ simultaneous, F (jInvariant (coord z.fst)) (jInvariant (coord z.snd))) :
    (optima pair.data.e (inside (C : Set Plane))).Finite :=
  (finite_optima_iff C).mpr (finite_simultaneous_of_balance h hd he hF)

variable {T : ModelObj} {f : T.X → Plane} (hf : T.M.RegularInCharts M f)

theorem finiteOptima_of_balance (h : StableBalance d e (CuspBalance.Equation R)) (hd : 0 < d) (he : 0 < e)
    (hr : ∀ t, AtInfinity.value R (jInvariant (coord (f t).fst)) (jInvariant (coord (f t).snd)) = 0) :
    (pair.pullback hf).FiniteOptima := by
  have hh : ∀ z ∈ (hf.imageClosure (whole T.X) : Set Plane),
      AtInfinity.value R (jInvariant (coords z 0)) (jInvariant (coords z 1)) = 0 :=
    closure_minimal (image_subset_iff.mpr (fun t _ => hr t)) (closed_j_relation R 0 1)
  exact finiteOptima_map hf fun _ hc => finite_simultaneous_of_balance h hd he (fun z hz => hh z (hc hz.1))

theorem zilberPink_of_lowerWeight {u : ℂ} (h : LowerWeight d e R) (hd : 0 < d) (he : 0 < e)
    (hu : ∀ σ : ℂ ≃+* ℂ, ‖σ u‖ = 1)
    (hr : ∀ t, jInvariant (coord (f t).fst)^d - u * jInvariant (coord (f t).snd)^e =
      AtInfinity.value R (jInvariant (coord (f t).fst)) (jInvariant (coord (f t).snd))) :
    (pair.pullback hf).PullbackZilberPink := by
  apply ((pair.pullback hf).pullbackZilberPink_iff).mpr
  apply finiteOptima_of_balance hf (h.stableBalance hu) hd he
  intro t
  rw [value_binomial,hr,sub_self]

variable {P Q : Polynomial ℂ}

theorem finite_simultaneous_monic (hP : P.Monic) (hQ : Q.Monic) (hd : 0 < P.natDegree) (he : 0 < Q.natDegree)
    (hF : ∀ z ∈ (C : Set Plane) ∩ simultaneous, P.eval (jInvariant (coord z.fst)) = Q.eval (jInvariant (coord z.snd)))
    (hc : sdim C ≤ 1) (ha : pair.data.a C = 2) : ((C : Set Plane) ∩ simultaneous).Finite := by
  refine finite_simultaneous_of_balance (stableBalance_difference hP hQ hd he) hd he (fun z hz => ?_) hc ha
  rw [CuspBalance.Equation,value_difference,hF z hz,sub_self]

theorem finiteOptima_of_monic (hP : P.Monic) (hQ : Q.Monic) (hd : 0 < P.natDegree) (he : 0 < Q.natDegree)
    (hr : ∀ t, P.eval (jInvariant (coord (f t).fst)) = Q.eval (jInvariant (coord (f t).snd))) :
    (pair.pullback hf).FiniteOptima := by
  apply finiteOptima_of_balance hf (stableBalance_difference hP hQ hd he) hd he
  intro t
  rw [value_difference,hr,sub_self]

theorem zilberPink_of_monic (hP : P.Monic) (hQ : Q.Monic) (hd : 0 < P.natDegree) (he : 0 < Q.natDegree)
    (hr : ∀ t, P.eval (jInvariant (coord (f t).fst)) = Q.eval (jInvariant (coord (f t).snd))) :
    (pair.pullback hf).PullbackZilberPink :=
  ((pair.pullback hf).pullbackZilberPink_iff).mpr (finiteOptima_of_monic hf hP hQ hd he hr)

end
end ZilberPink.Legendre.PeriodSquare
