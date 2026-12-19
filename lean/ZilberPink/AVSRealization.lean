import ZilberPink.AVSInvariant
import ZilberPink.AVSDiagonal

/-!
# Realization of the Betti square on the fiber product

The comparison is an isomorphism with the span of the
geometric matrices. The vector and diagonal embedding
come from the same integral coordinates as on the
complex Betti square.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Set Arithmetic EndHodge

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z) (B : D.moving.variation.SquareSpan z hs)
    {K Γ : Type*} [Field K] [CharZero K] [Group Γ] {N : Subgroup Γ} [N.Normal]
    {σ : N →* Square K D.s} (A : D.AdjointExtension σ)

structure BettiSquareExtension where
  compare : matrixSpan σ ≃ₗ[K] (Fin B.s → K)
  matrix : fiberPair N →* Square K B.s
  coordinates : ∀ T, compare T = B.encodeField K T.val
  formula : ∀ g T, (compare.symm ((matrix g).mulVec (compare T))).val =
    A.matrixAction g.val.2 * T.val * A.matrixAction g.val.1⁻¹
  twoLoops : ∀ a b, matrix (fiberGeometric N a b) = B.sandwichMatrix K (σ a⁻¹) (σ b)
  diagonal : ∀ g x, (matrix (fiberDiagonal N g)).mulVec (D.diagonalField B K x) =
    D.diagonalField B K (A.action g x)
  seed_fixed : ∀ g, (matrix (fiberDiagonal N g)).mulVec (fun i => (B.encodeInt 1 i : K)) =
    fun i => (B.encodeInt 1 i : K)
  seed_cyclic : Submodule.span K (range fun g : fiberKernel N =>
    (matrix g.val).mulVec (fun i => (B.encodeInt 1 i : K))) = ⊤
  closure : ∀ g, InClosure K (range (matrix.comp (fiberKernel N).subtype)) (matrix g)
  trace : TraceSeparates (matrix.comp (fiberKernel N).subtype)
  simple : MultiplicityFree (matrixRep (matrix.comp (fiberKernel N).subtype))

variable (R : D.moving.variation.monodromyGroup z → Square ℤ D.s)
    (hR : ∀ j, (R j).map (Int.castRingHom ℂ) = j.val.l)
    (hl : range (fun j => (R j).map (Int.castRingHom K)) ⊆ range σ)
    (he : Submodule.span K (range σ) = Submodule.span K (range fun j => (R j).map (Int.castRingHom K)))
    (hz : ∀ g, InClosure K (range σ) (A.matrixAction g))

noncomputable def extendBettiSquare : D.BettiSquareExtension B A where
  compare := B.matrixSpanEquiv R hR σ he
  matrix := B.fiberAction R hR σ he A.matrixAction hz
  coordinates := B.matrixSpanEquiv_apply R hR σ he
  formula g T := by
    change ((B.matrixSpanEquiv R hR σ he).symm
      ((B.squareAction R hR σ he A.matrixAction hz g.val).mulVec (B.matrixSpanEquiv R hR σ he T))).val = _
    rw [B.squareAction_intertwine, LinearEquiv.symm_apply_apply, twoSided_apply]
  twoLoops := B.fiberAction_geometric R hR σ he A.matrixAction hz A.matrixAction_restricts
  diagonal := D.diagonalField_intertwine B R hR he A hz
  seed_fixed := B.fiberAction_diagonal R hR σ he A.matrixAction hz
  seed_cyclic := B.geometricAction_seed_cyclic R hR σ he A.matrixAction hz A.matrixAction_restricts
  closure := B.fiberAction_inClosure R hR σ he A.matrixAction hz A.matrixAction_restricts
  trace := B.geometricAction_trace_separates R hR σ he A.matrixAction hz A.matrixAction_restricts
  simple := B.geometricAction_multiplicityFree R hR σ he A.matrixAction hz A.matrixAction_restricts hl

namespace BettiSquareExtension

variable {D B A} (E : D.BettiSquareExtension B A)

omit [CharZero K]

noncomputable def geometric : fiberKernel N →* Square K B.s := E.matrix.comp (fiberKernel N).subtype

theorem compare_one : E.compare 1 = fun i => (B.encodeInt 1 i : K) := by
  rw [E.coordinates]
  exact B.encodeField_one K

theorem loop (a b : N) (γ : Path ((M.segre M).point ⟨z,z⟩) ((M.segre M).point ⟨z,z⟩))
    {L P : Square ℤ D.s} {T : Square ℤ B.s}
    (h₁ : L.map (Int.castRingHom ℂ) = (D.moving.variation.transportChange ((M.regular_fst M).onPath γ)).v)
    (h₂ : P.map (Int.castRingHom ℂ) = (D.moving.variation.transportChange ((M.regular_snd M).onPath γ)).l)
    (ht : T.map (Int.castRingHom ℂ) = (B.sub.variation.transportChange γ).l)
    (ha : σ a⁻¹ = L.map (Int.castRingHom K)) (hb : σ b = P.map (Int.castRingHom K)) :
    E.geometric (fiberLift N a b) = T.map (Int.castRingHom K) := by
  change E.matrix (fiberGeometric N a b) = _
  rw [E.twoLoops, ha, hb, B.sandwichMatrix_transport K γ h₁ h₂ ht]

theorem unique (F : D.BettiSquareExtension B A) : E = F := by
  have hc : E.compare = F.compare := LinearEquiv.ext fun T => (E.coordinates T).trans (F.coordinates T).symm
  have hm : E.matrix = F.matrix := by
    apply MonoidHom.ext
    intro g
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    obtain ⟨T,rfl⟩ := E.compare.surjective v
    apply E.compare.symm.injective
    apply Subtype.ext
    rw [E.formula, hc, F.formula]
  cases E
  cases F
  cases hc
  cases hm
  rfl

end BettiSquareExtension

end ZilberPink.Coordinates.Variation.MonodromySplit
