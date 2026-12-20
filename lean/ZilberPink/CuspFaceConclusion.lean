import ZilberPink.CuspFaceControl
import ZilberPink.CuspBranchesConclusion

/-!
# The modular square when all finite limits at infinity are singular moduli

Separate equations may be supplied for the two orientations.
-/

namespace ZilberPink.Legendre.PeriodSquare

open Coordinates AffineLine AtInfinity Set CuspBranches CuspFace
noncomputable section

variable {C : Subvariety Plane} {P Q : Bivar}

theorem finite_simultaneous_of_regularInfinity (hP : RegularInfinity P) (hQ : RegularInfinity Q)
    (he : ∀ z ∈ (C : Set Plane) ∩ simultaneous, value P (jInvariant (coord z.fst)) (jInvariant (coord z.snd)) = 0)
    (hr : ∀ z ∈ (C : Set Plane) ∩ simultaneous, value Q (jInvariant (coord z.snd)) (jInvariant (coord z.fst)) = 0)
    (hc : sdim C ≤ 1) (ha : pair.data.a C = 2) : ((C : Set Plane) ∩ simultaneous).Finite := by
  obtain ⟨b,hb⟩ := controlled hP hQ
  exact (finite_controlled hc ha b).subset fun z hz => ⟨hz,hb _ hz.2.1 _ hz.2.2 (he z hz) (hr z hz)⟩

theorem finite_optima_of_singular_limits (hP : Axis P.leadingCoeff) (hQ : Axis Q.leadingCoeff)
    (he : ∀ z ∈ (C : Set Plane) ∩ simultaneous, value P (jInvariant (coord z.fst)) (jInvariant (coord z.snd)) = 0)
    (hr : ∀ z ∈ (C : Set Plane) ∩ simultaneous, value Q (jInvariant (coord z.snd)) (jInvariant (coord z.fst)) = 0) :
    (optima pair.data.e (inside (C : Set Plane))).Finite :=
  (finite_optima_iff C).mpr
    (finite_simultaneous_of_regularInfinity (regularInfinity_of_axis hP) (regularInfinity_of_axis hQ) he hr)

variable {T : ModelObj} {f : T.X → Plane} (hf : T.M.RegularInCharts M f)

theorem finiteOptima_of_singular_limits (hP : Axis P.leadingCoeff) (hQ : Axis Q.leadingCoeff)
    (he : ∀ t, value P (jInvariant (coord (f t).fst)) (jInvariant (coord (f t).snd)) = 0)
    (hr : ∀ t, value Q (jInvariant (coord (f t).snd)) (jInvariant (coord (f t).fst)) = 0) :
    (pair.pullback hf).FiniteOptima := by
  have ha (R : Bivar) (i j : Fin 2) (hh : ∀ t,
      value R (jInvariant (coords (f t) i)) (jInvariant (coords (f t) j)) = 0) :
      ∀ z ∈ (hf.imageClosure (whole T.X) : Set Plane),
        value R (jInvariant (coords z i)) (jInvariant (coords z j)) = 0 :=
    closure_minimal (image_subset_iff.mpr (fun t _ => hh t)) (closed_j_relation R i j)
  exact finiteOptima_map hf fun _ hc => finite_simultaneous_of_regularInfinity
    (regularInfinity_of_axis hP) (regularInfinity_of_axis hQ)
    (fun z hz => ha P 0 1 he z (hc hz.1)) (fun z hz => ha Q 1 0 hr z (hc hz.1))

theorem zilberPink_of_singular_limits (hP : Axis P.leadingCoeff) (hQ : Axis Q.leadingCoeff)
    (he : ∀ t, value P (jInvariant (coord (f t).fst)) (jInvariant (coord (f t).snd)) = 0)
    (hr : ∀ t, value Q (jInvariant (coord (f t).snd)) (jInvariant (coord (f t).fst)) = 0) :
    (pair.pullback hf).PullbackZilberPink :=
  ((pair.pullback hf).pullbackZilberPink_iff).mpr (finiteOptima_of_singular_limits hf hP hQ he hr)

open Polynomial CuspBalance

private theorem difference_axis (P Q : Polynomial ℂ) (hp : 0 < P.natDegree) : Axis (difference P Q).leadingCoeff := by
  have hn : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp)
  have he : (difference P Q).natDegree = P.natDegree := by
    unfold difference
    rw [natDegree_sub_eq_left_of_natDegree_lt,natDegree_map_eq_of_injective Polynomial.C_injective]
    rw [natDegree_C,natDegree_map_eq_of_injective Polynomial.C_injective]
    exact hp
  rw [← coeff_natDegree,he,difference,coeff_sub,coeff_map,coeff_C,if_neg hp.ne',sub_zero,coeff_natDegree]
  simp [Axis,hn]

theorem zilberPink_of_polynomials {P Q : Polynomial ℂ} (hP : 0 < P.natDegree) (hQ : 0 < Q.natDegree)
    (he : ∀ t, P.eval (jInvariant (coord (f t).fst)) = Q.eval (jInvariant (coord (f t).snd))) :
    (pair.pullback hf).PullbackZilberPink :=
  zilberPink_of_singular_limits hf (difference_axis P Q hP) (difference_axis Q P hQ)
    (fun t => by rw [value_difference,he,sub_self]) (fun t => by rw [value_difference,he,sub_self])

end
end ZilberPink.Legendre.PeriodSquare
