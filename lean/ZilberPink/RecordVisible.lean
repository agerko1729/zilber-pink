import ZilberPink.RecordFixed

/-!
# A relatively open nonempty part of the input lifts to the common level set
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

def visible : Set (openObj q hq).X := {x | R.atPoint x ∈ region (Markers.cut (R.P K))}

theorem open_visible : IsOpen (R.visible K) := by
  let f := bind₁ R.lift (Markers.cut (R.P K))
  have he : R.visible K = {x : (openObj q hq).X | eval (back _ x).val f = 0}ᶜ := by
    ext x
    have hh := aeval_bind₁ (back _ x).val R.lift (Markers.cut (R.P K))
    simp only [aeval_eq_eval] at hh
    change MvPolynomial.eval (write R.lift (back _ x).val) (Markers.cut (R.P K)) ≠ 0 ↔ eval (back _ x).val f ≠ 0
    dsimp only [f]
    rw [hh]
    rfl
  rw [he]
  exact (closed_zero _ _ f).isOpen_compl

theorem exists_fixed {x : (openObj q hq).X} (hx : x ∈ (Y : Set (openObj q hq).X))
    (hv : x ∈ R.visible K) : ∃ y ∈ R.fixed K, R.projection K y = x := by
  let y := into (Markers.cut (R.P K)) ⟨R.atPoint x,hv⟩
  have he : R.vector K y = R.atPoint x := by simp only [vector,y,back_into]
  refine ⟨y,fun j => (R.detect_eq K j y).mpr ?_,?_⟩
  · rw [he]
    exact (R.eqn x).mp hx j
  have hd : back _ (R.projection K y) = back _ x := Subtype.ext (by rw [back_proj,he,atPoint_proj])
  exact (into_back _ _).symm.trans ((congrArg (into _) hd).trans (into_back _ x))

end Recording

end AffinePrincipal.Incidence
end
end ZilberPink.Coordinates
