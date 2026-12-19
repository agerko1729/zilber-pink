import ZilberPink.RecordMaps

/-!
# The common level set of the recorded functions projects injectively into the input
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

variable (K : R.amplifiers)

def fixed : Set (R.big K).X := {x | ∀ j, R.detect K j x = (K j).center}

theorem vector_eq {x : (R.big K).X} (hx : x ∈ R.fixed K) :
    R.atPoint (R.projection K x) = R.vector K x := by
  rw [atPoint,back_proj]
  exact R.right _ (fun j => (R.detect_eq K j x).mp (hx j))

theorem fixed_inj : InjOn (R.projection K) (R.fixed K) := by
  intro x hx y hy he
  have hv : R.vector K x = R.vector K y := by rw [← R.vector_eq K hx,← R.vector_eq K hy,he]
  let p := Markers.cut (R.P K)
  have hh : back p x = back p y := Subtype.ext hv
  exact (into_back p x).symm.trans ((congrArg (into p) hh).trans (into_back p y))

theorem fixed_maps : MapsTo (R.projection K) (R.fixed K) (Y : Set (openObj q hq).X) := by
  intro x hx
  apply (R.eqn _).mpr
  intro j
  change value (R.atPoint (R.projection K x)) _ = _
  rw [R.vector_eq K hx]
  exact (R.detect_eq K j x).mp (hx j)

end Recording

end AffinePrincipal.Incidence
end
end ZilberPink.Coordinates
