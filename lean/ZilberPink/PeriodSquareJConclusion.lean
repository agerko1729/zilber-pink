import ZilberPink.PeriodSquareJPolynomial

/-!
# The atypical-locus conclusion for regular families satisfying two modular equations
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine

namespace PeriodSquare

open AtInfinity

variable {T : ModelObj} {f : T.X → Plane} (hf : T.M.RegularInCharts M f) {P Q : Bivar}

theorem finiteOptima_of_j_relations (h : CMRoots P) (k : CMRoots Q) (hp : NoLines P) (hq : NoLines Q)
    (he : ∀ t, value P (jInvariant (coord (f t).fst)) (jInvariant (coord (f t).snd)) = 0)
    (hr : ∀ t, value Q (jInvariant (coord (f t).snd)) (jInvariant (coord (f t).fst)) = 0) :
    (pair.pullback hf).FiniteOptima := by
  have ha (R : Bivar) (i j : Fin 2) (hh : ∀ t,
      value R (jInvariant (coords (f t) i)) (jInvariant (coords (f t) j)) = 0) :
      ∀ z ∈ (hf.imageClosure (whole T.X) : Set Plane),
        value R (jInvariant (coords z i)) (jInvariant (coords z j)) = 0 :=
    closure_minimal (image_subset_iff.mpr (fun t _ => hh t)) (closed_j_relation R i j)
  let u := fun z : Plane => (coord z.fst,coord z.snd)
  have hi : Injective u := fun x y hh => ProjectiveModel.Product.ext
    (coord_injective (congrArg Prod.fst hh)) (coord_injective (congrArg Prod.snd hh))
  apply finiteOptima_map hf
  intro C hC _ _
  exact ((finite_relations h k hp hq).preimage hi.injOn).subset fun z hz =>
    ⟨hz.2.1,hz.2.2,ha P 0 1 he _ (hC hz.1),ha Q 1 0 hr _ (hC hz.1)⟩

theorem zilberPink_of_j_relations (h : CMRoots P) (k : CMRoots Q) (hp : NoLines P) (hq : NoLines Q)
    (he : ∀ t, value P (jInvariant (coord (f t).fst)) (jInvariant (coord (f t).snd)) = 0)
    (hr : ∀ t, value Q (jInvariant (coord (f t).snd)) (jInvariant (coord (f t).fst)) = 0) :
    (pair.pullback hf).PullbackZilberPink :=
  ((pair.pullback hf).pullbackZilberPink_iff).mpr (finiteOptima_of_j_relations hf h k hp hq he hr)

end PeriodSquare
end
end ZilberPink.Legendre
