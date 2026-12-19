import ZilberPink.AAHCyclic
import ZilberPink.AAHPolarization

/-!
# The integral pointed trace system of a variation

This is a realization on one smooth irreducible base.
No hypothesis on a family of such bases or on an
arithmetic action on the fundamental group is involved.
-/

namespace ZilberPink.Coordinates.Variation

open Set Module Matrix

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (z : X)

theorem integerPiMatrices_scalePolarization {k : ℤ} (hk : 0 < k) :
    (V.scalePolarization hk).integerPiMatrices z = V.integerPiMatrices z := by
  apply MonoidHom.ext
  intro a
  have he : (V.scalePolarization hk).piMatrices (M.point z) a = V.piMatrices (M.point z) a := rfl
  rw [← integerPiMatrices_cast,← integerPiMatrices_cast] at he
  exact Matrix.ext fun i j => Int.cast_injective (congrFun (congrFun he i) j)

variable [IrreducibleSpace X] (hs : M.Smooth)

theorem exists_integral_pointed_system (hr : 0 < r) :
    ∃ (D : V.SquareSpan z hs) (B : Basis (Fin D.s) ℤ (V.loopOrder z)) (i : Fin D.s)
      (k : ℤ) (hk : 0 < k) (Q : Matrix (Fin D.s) (Fin D.s) ℤ),
      i.val = 0 ∧ B i = 1 ∧
      let W := (D.orderVariation B).scalePolarization hk
      let P := D.orderPointed B
      let R := Trace.reduce (Int.castRingHom ℚ) P
      W.weight = 0 ∧ (∀ y, W.Q y = Q.map (Int.castRingHom ℚ)) ∧ W.integerPiMatrices z = P.P ∧
        Submodule.span ℤ (range fun a => (P.P a).mulVec (Pi.single i 1)) = ⊤ ∧
        Submodule.span ℚ (range fun a => R.row ᵥ* R.P a) = ⊤ ∧
        (∀ a, Trace.coefficient P i a = (V.integerPiMatrices z a).trace) ∧
        ∀ t : ℂ, t ≠ 0 →
          let T := torusOperator 0 W.label (W.H z z) t
          T.mulVec (Pi.single i 1) = Pi.single i 1 ∧
            ∀ v : Vec D.s, ∑ j, (P.row j : ℂ) * T.mulVec v j = ∑ j, (P.row j : ℂ) * v j := by
  obtain ⟨D⟩ := V.squareSpan_smooth hs z
  obtain ⟨B,i,h₀,hi⟩ := D.exists_orderBasis_first hr
  obtain ⟨k,hk,Q,hQ⟩ := (D.orderLattice B).exists_integral_polarization hs
  refine ⟨D,B,i,k,hk,Q,h₀,hi,rfl,hQ,?_,D.orderPointed_cyclic B hi,D.orderPointed_dual B hi ℚ,
    D.orderPointed_coefficient B hi,fun _ ht => ⟨D.orderVariation_seed_hodge B hi ht,D.orderVariation_row_hodge B ht⟩⟩
  rw [integerPiMatrices_scalePolarization,D.orderVariation_action]

end ZilberPink.Coordinates.Variation
