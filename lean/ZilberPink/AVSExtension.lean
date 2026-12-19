import ZilberPink.AVSEquiv
import ZilberPink.AVSAction
import ZilberPink.AVSTransport

/-!
# Extending the Betti square by a matrix representation

Transport two-sided multiplication to the coordinates of
the saturated square via its integral retraction. The
identity has the same integral coordinates in every field.
-/

namespace ZilberPink.Coordinates.Variation.SquareSpan

open Set Arithmetic EndHodge HodgeSum

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {z : X} {hs : M.Smooth}
    (B : V.SquareSpan z hs) {K Γ : Type*} [Field K] [CharZero K] [Group Γ]
    {N : Subgroup Γ} (R : V.monodromyGroup z → Square ℤ r)
    (hR : ∀ j, (R j).map (Int.castRingHom ℂ) = j.val.l) (σ : N →* Square K r)
    (he : Submodule.span K (range σ) = Submodule.span K (range fun j => (R j).map (Int.castRingHom K)))
    (ρ : Γ →* Square K r) (hz : ∀ g, InClosure K (range σ) (ρ g))

noncomputable def squareAction : Γ × Γ →* Square K B.s :=
  Matrix.toLinAlgEquiv'.symm.toMonoidHom.comp
    ((B.matrixSpanEquiv R hR σ he).conjRingEquiv.toMonoidHom.comp (twoSided σ ρ hz))

theorem squareAction_apply (g : Γ × Γ) (x : Fin B.s → K) :
    (B.squareAction R hR σ he ρ hz g).mulVec x =
      B.matrixSpanEquiv R hR σ he (twoSided σ ρ hz g ((B.matrixSpanEquiv R hR σ he).symm x)) :=
  LinearMap.toMatrix'_mulVec ((B.matrixSpanEquiv R hR σ he).conjRingEquiv (twoSided σ ρ hz g)) x

theorem squareAction_intertwine (g : Γ × Γ) (T : matrixSpan σ) :
    (B.squareAction R hR σ he ρ hz g).mulVec (B.matrixSpanEquiv R hR σ he T) =
      B.matrixSpanEquiv R hR σ he (twoSided σ ρ hz g T) := by
  rw [squareAction_apply, LinearEquiv.symm_apply_apply]

theorem squareAction_eq (g : Γ × Γ) :
    B.squareAction R hR σ he ρ hz g = B.sandwichMatrix K (ρ g.1⁻¹) (ρ g.2) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  rw [squareAction_apply, matrixSpanEquiv_apply, twoSided_apply, matrixSpanEquiv_symm_apply, sandwichMatrix_mulVec]

theorem squareAction_diagonal (g : Γ) :
    (B.squareAction R hR σ he ρ hz (g,g)).mulVec (fun i => (B.encodeInt 1 i : K)) =
      fun i => (B.encodeInt 1 i : K) := by
  rw [← encodeField_one]
  change (B.squareAction R hR σ he ρ hz (g,g)).mulVec (B.matrixSpanEquiv R hR σ he 1) =
    B.matrixSpanEquiv R hR σ he 1
  rw [squareAction_intertwine, twoSided_diagonal]

variable [N.Normal]

noncomputable def fiberAction : fiberPair N →* Square K B.s :=
  (B.squareAction R hR σ he ρ hz).comp (fiberPair N).subtype

theorem fiberAction_diagonal (g : Γ) :
    (B.fiberAction R hR σ he ρ hz (fiberDiagonal N g)).mulVec (fun i => (B.encodeInt 1 i : K)) =
      fun i => (B.encodeInt 1 i : K) := B.squareAction_diagonal R hR σ he ρ hz g

theorem fiberAction_geometric (hr : ∀ a : N, ρ a = σ a) (a b : N) :
    B.fiberAction R hR σ he ρ hz (fiberGeometric N a b) = B.sandwichMatrix K (σ a⁻¹) (σ b) := by
  rw [fiberAction, MonoidHom.comp_apply, squareAction_eq]
  change B.sandwichMatrix K (ρ (a⁻¹ : N)) (ρ b) = _
  rw [hr, hr]

theorem fiberAction_loop (hr : ∀ a : N, ρ a = σ a) (a b : N)
    (γ : Path ((M.segre M).point ⟨z,z⟩) ((M.segre M).point ⟨z,z⟩))
    {L P : Square ℤ r} {T : Square ℤ B.s}
    (hl : L.map (Int.castRingHom ℂ) = (V.transportChange ((M.regular_fst M).onPath γ)).v)
    (hp : P.map (Int.castRingHom ℂ) = (V.transportChange ((M.regular_snd M).onPath γ)).l)
    (ht : T.map (Int.castRingHom ℂ) = (B.sub.variation.transportChange γ).l)
    (ha : σ a⁻¹ = L.map (Int.castRingHom K)) (hb : σ b = P.map (Int.castRingHom K)) :
    B.fiberAction R hR σ he ρ hz (fiberGeometric N a b) = T.map (Int.castRingHom K) := by
  rw [fiberAction_geometric B R hR σ he ρ hz hr, ha, hb, B.sandwichMatrix_transport K γ hl hp ht]

end ZilberPink.Coordinates.Variation.SquareSpan
