import ZilberPink.LevelReturnGraph
import ZilberPink.LevelReturnSubstitution
import ZilberPink.LevelReturnFixed
import ZilberPink.LevelReturnDeck

/-!
# Deck transformations over the same field as the pointed kernel cover
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic

open Set Function Module Filter RiemannCover Trace GaloisPacket
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)
open LevelReturn Separation SheetReturns
namespace KernelAt
variable {hG hx} {H : Type} [Group H] {ρ : M.LoopCompletion x →* H} (A : hG.KernelAt hx ρ)

theorem defined_deck (g : ρ.range) : Model.Defined (M:=Model.of (A.L.deck A.realizes g).joint) A.E A.L.u :=
  A.defined_arrow _ ((A.L.deck_proj A.realizes g _).trans (congrArg Subtype.val A.L.atMark))

theorem arithmetic_deck (g : ρ.range) : ArithmeticPiece A.field (A.L.deck A.realizes g).joint.affine := by
  haveI : PathConnectedSpace (Model.of (A.L.deck A.realizes g).joint).Ω := A.L.path
  exact arithmetic_of_defined (A.defined_deck g) A.punctures

theorem equivariant (g : ρ.range) (σ : ℂ ≃+* ℂ) (hs : ∀ v ∈ A.field, σ v = v)
    {x y : A.L.N.Ω} (he : A.L.N.F.pos y = σ ∘ A.L.N.F.pos x) :
    A.L.N.F.pos ((A.L.deck A.realizes g).map y) = σ ∘ A.L.N.F.pos ((A.L.deck A.realizes g).map x) := by
  let B := A.L.deck A.realizes g
  have ht := B.realize_graph ((A.arithmetic_deck g).sends σ hs (B.joint.pos_mem x)) (z:=y) (by
    intro i
    rw [Function.comp_apply,B.input_at,he]
    rfl)
  funext i
  simpa only [Function.comp_apply,B.output_at] using congrFun ht.symm (Arrow.output _ _ i)

theorem deck_inField {K : CoeffField} [NumberField K] (hK : A.field ≤ K)
    (z : A.L.N.Ω) (hz : ∀ i, A.L.N.F.pos z i ∈ K) (g : ρ.range) (i) :
    A.L.N.F.pos ((A.L.deck A.realizes g).map z) i ∈ K := by
  apply A.mem_of_fixed hK
  intro σ hσ
  have he : A.L.N.F.pos z = σ ∘ A.L.N.F.pos z := funext fun i => (hσ _ (hz i)).symm
  exact (congrFun (A.equivariant g σ (fun _ h => hσ _ (hK h)) he) i).symm

theorem fiber_inField [IrreducibleSpace X] [Finite H] {K : CoeffField} [NumberField K]
    (hK : A.field ≤ K) (z : A.L.N.Ω) (hz : ∀ i, A.L.A.joint.pos z i ∈ K)
    (y : A.L.N.Ω) (hy : A.L.A.map y = A.L.A.map z) (i) : A.L.A.joint.pos y i ∈ K := by
  haveI : PathConnectedSpace G.planeModel.Ω := M.pathConnected_points
  obtain ⟨g,hg⟩ := (A.L.deckFiber A.realizes z).surjective ⟨y,hy⟩
  have h : (A.L.deck A.realizes g).map z = y := congrArg Subtype.val hg
  rcases Arrow.indices i with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · rw [A.L.A.input_at,← h]
    exact A.deck_inField hK z (fun k => (A.L.A.input_at z k) ▸ hz _) g _
  rw [A.L.A.output_at,hy,← A.L.A.output_at]
  exact hz _

end KernelAt
end
end ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic
