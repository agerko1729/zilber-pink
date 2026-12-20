import ZilberPink.RationalSweepBound
import ZilberPink.RationalPointSystem

/-!
# Arithmetic drops for variations with closed period embeddings
-/

namespace ZilberPink.Coordinates.RationalSweep

open AffinePrincipal AffinePrincipal.Markers
noncomputable section
variable {k : ℕ}

def EmbeddedThrough (k : ℕ) : Prop :=
  ∀ E : EmbeddedSystem, E.RationalBase → Bound E.V (whole E.B.X) k

theorem EmbeddedThrough.onCut (h : EmbeddedThrough k) {d : ℕ} (q : RationalPolynomial d)
    (hq : q ≠ 0) {r : ℕ} (V : Variation (base _ (rationalMap_ne hq)).M r) :
    Bound V (whole (base _ (rationalMap_ne hq)).X) k := by
  let p := rationalMap d q
  have hp : p ≠ 0 := rationalMap_ne hq
  let W := V.weightOneRealization
  let z : (base p hp).X := Classical.choice inferInstance
  obtain ⟨_,F,he⟩ := exists_identity_factor p hp W z
  let E : EmbeddedSystem := ⟨d,cut p,cut_ne p hp,enlarged p hp W,z,F,he⟩
  have hW : W ∈ family p hp W := List.mem_cons_self
  have hh : Bound W.V (whole (base p hp).X) k :=
    (h E ⟨rationalCut q,map_cut q⟩).representation (WeightedVariation.quotient_of_mem hW).representation
  simpa only [Bound,W,V.weightOneRealization_defect] using hh

private theorem on_rational_open (h : CMSweep.Through k) {d : ℕ} (p : PrimeChart.Pol d)
    (hp : p ≠ 0) (q : RationalPolynomial d) (hq : rationalMap d q = p)
    (W : WeightedVariation (obj p hp).M 1) : Bound W.V (whole (obj p hp).X) k := by
  subst p
  have hn : q ≠ 0 := fun h' => hp (by rw [h',map_zero])
  exact h d q hn W _ (obj _ hp).M.definedOverAlgebraics_univ

theorem embedded_of_through (h : CMSweep.Through k) : EmbeddedThrough k := by
  rintro E ⟨q,hq⟩
  exact on_rational_open h E.p E.hp q hq E.W

end
end ZilberPink.Coordinates.RationalSweep
