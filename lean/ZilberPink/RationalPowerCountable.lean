import ZilberPink.RationalPowerRepresentatives

/-!
# A countable family of finiteness assertions
-/

namespace ZilberPink.Coordinates

open Set AffinePrincipal Cardinal
noncomputable section

namespace RationalMovingTest

abbrev Inputs {B : ModelObj} {r : ℕ} (V : Variation B.M r) :=
  {Y : Subvariety B.X // Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X) ∧
    0 < V.data.p Y ∧ ∃ x ∈ (Y : Set B.X), 2 ≤ V.data.a Y - V.pointOrbitRank x}

abbrev Cases (B : ModelObj) :=
  (r : ℕ) × (V : {V : Variation B.M r // V ∈ B.movingRepresentatives r}) × Inputs V.val

abbrev Index :=
  (d : ℕ) × (q : {q : RationalPolynomial d // q ≠ 0}) × Cases (obj (rationalMap d q.val) (rationalMap_ne q.property))

private theorem countable_cases (B : ModelObj) : Countable (Cases B) := by
  haveI (r : ℕ) (V : Variation B.M r) : Countable (Inputs V) :=
    (B.countable_arithmetic_inputs.mono (fun _ h => h.1)).to_subtype
  unfold Cases
  infer_instance

theorem countable_index : Countable Index := by
  haveI (d : ℕ) : Countable (RationalPolynomial d) := mk_le_aleph0_iff.mp
    (MvPolynomial.cardinalMk_le_max.trans (max_le (max_le mk_le_aleph0 mk_le_aleph0) le_rfl))
  haveI (B : ModelObj) : Countable (Cases B) := countable_cases B
  unfold Index
  infer_instance

/-- Each index asks for one finiteness assertion on one irreducible
arithmetic input. Its optima can be defined over the complex numbers. -/
def FiniteAt : Index → Prop
  | ⟨d,q,_,V,Y⟩ =>
    let B := obj (rationalMap d q.val) (rationalMap_ne q.property)
    (optima V.val.data.e (inside (Y.val : Set B.X))).Finite

end RationalMovingTest

theorem rationalWholeTest_iff_countable :
    RationalWholeTest ↔ ∀ i : RationalMovingTest.Index, RationalMovingTest.FiniteAt i := by
  rw [rationalWholeTest_iff_representatives]
  constructor
  · rintro h ⟨d,⟨q,hq⟩,r,⟨V,hV⟩,⟨Y,hy,hp,he⟩⟩
    exact h d q hq r V hV Y hy hp he
  exact fun h d q hq r V hV Y hy hp he => h ⟨d,⟨q,hq⟩,r,⟨V,hV⟩,⟨Y,hy,hp,he⟩⟩

end
end ZilberPink.Coordinates
