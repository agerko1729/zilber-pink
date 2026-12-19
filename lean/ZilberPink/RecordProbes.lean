import ZilberPink.RecordFixed
import ZilberPink.AmplifiedOptimal

/-!
# Optimality on the input implies optimality on the entire rational open
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace AffinePrincipal.Incidence

open PrimeChart MvPolynomial
variable {d n : ℕ}

namespace Recording

variable {q : RatPol d} {hq : q ≠ 0} {Y : Subvariety (openObj q hq).X}
  (R : Recording (rationalMap d q) (rationalMap_ne hq) Y)

variable (K : R.amplifiers) (W : WeightedVariation (openObj q hq).M 1)

def probes : List (WeightedVariation (R.big K).M 1) :=
  WeightedVariation.pullback (R.proj_regular K) W ::
    Finset.univ.toList.map (fun j => WeightedVariation.pullback (R.detect_regular K j) (K j).W)

theorem optimal_probe {x : (R.big K).X} (hx : x ∈ R.fixed K)
    (ho : point (R.projection K x) ∈ optima W.V.data.e (inside (Y : Set (openObj q hq).X))) :
    point x ∈ optima (WeightedVariation.sum (R.probes K W)).V.data.e univ := by
  let L := R.probes K W
  refine lift_optimal (R.proj_regular K) W (L:=L) List.mem_cons_self ho (fun Z hz => ?_)
  by_cases he : (Z : Set (R.big K).X) ⊆ R.fixed K
  · exact Or.inl ⟨image_subset_iff.mpr (fun _ hy => R.fixed_maps K (he hy)),(R.fixed_inj K).mono he⟩
  obtain ⟨y,hy,hm⟩ := not_subset.mp he
  obtain ⟨j,hj⟩ := not_forall.mp hm
  have hj' : WeightedVariation.pullback (R.detect_regular K j) (K j).W ∈ L :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,by simp,rfl⟩)
  have h := (K j).movement (R.detect_regular K j) hj' hz (hx j) ⟨y,hy,hj⟩
  have ht : sdim (whole (R.big K).X) = R.dim := dimension _ _
  right
  exact lt_of_lt_of_le (by omega) h

end Recording

end AffinePrincipal.Incidence
end
end ZilberPink.Coordinates
