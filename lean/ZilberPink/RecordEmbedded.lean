import ZilberPink.RecordProbes
import ZilberPink.RationalPointSystem

/-!
# Embedding the amplified sum by periods without losing any optimal singleton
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

def enlarged := Markers.enlarged (R.P K) (R.nonzero K) (WeightedVariation.sum (R.probes K W))

theorem optimal_enlarged {x : (R.big K).X} (hx : x ∈ R.fixed K)
    (ho : point (R.projection K x) ∈ optima W.V.data.e (inside (Y : Set (openObj q hq).X))) :
    point x ∈ optima (R.enlarged K W).V.data.e univ := by
  let U := WeightedVariation.sum (R.probes K W)
  have hu : U ∈ Markers.family (R.P K) (R.nonzero K) U := List.mem_cons_self
  refine optima_subset_of_increments _ _ _ ?_ (R.optimal_probe K W hx ho)
  intro S _ T _ hst
  let V := (R.enlarged K W).V
  have h : V.data.a S - U.V.data.a S ≤ V.data.a T - U.V.data.a T :=
    (WeightedVariation.quotient_of_mem hu).increment (R.big K).smooth hst.le
  change (U.V.data.a T - sdim T) - (U.V.data.a S - sdim S) ≤
    (V.data.a T - sdim T) - (V.data.a S - sdim S)
  omega

theorem finite_points (h : RationalPointTest) :
    {x : (R.big K).X | point x ∈ optima (R.enlarged K W).V.data.e univ}.Finite := by
  let z : (R.big K).X := Classical.choice inferInstance
  obtain ⟨_,F,hf⟩ := Markers.exists_identity_factor (R.P K) (R.nonzero K) (WeightedVariation.sum (R.probes K W)) z
  let E : EmbeddedSystem := ⟨_,_,_,R.enlarged K W,z,F,hf⟩
  exact h E ⟨_,Markers.map_cut (R.scaled K)⟩

end Recording

end AffinePrincipal.Incidence
end
end ZilberPink.Coordinates
