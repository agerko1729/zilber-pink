import ZilberPink.LevelReturnDescent
import ZilberPink.LevelReturnConstants
import ZilberPink.LevelReturnCover
import ZilberPink.LevelReturnMatrices

/-!
# A finite-level arithmetic coordinate covering for the actual loop action
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic

open Set Function Module Filter RiemannCover Trace GaloisPacket
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)
open SheetReturns Separation LevelReturn
variable {H : Type} [Group H]

local instance : PathConnectedSpace G.planeModel.Ω := M.pathConnected_points

structure KernelAt (ρ : M.LoopCompletion x →* H) where
  E : SubfieldQ
  [finite : FiniteDimensional ℚ E]
  L : G.planeModel.Tower (M.point x)
  realizes : L.Realizes ρ
  punctures : ∀ a ∈ P, InField E a
  constants : E.fixingSubgroup ≤ (hG.inclusion hx).range
  acts : ∀ g : hG.galoisGroup hx, hG.inclusion hx g ∈ E.fixingSubgroup → ∀ a, ρ (hG.galoisAction hx g a) = ρ a
  base : Model.Defined E (G.planeMark x)
  level : Model.Defined E L.u
  joint : Model.Defined (M:=Model.of L.A.joint) E L.u

attribute [instance] KernelAt.finite

namespace KernelAt
variable {hG hx} {ρ : M.LoopCompletion x →* H} (A : hG.KernelAt hx ρ)

abbrev field := embedded A.E

def cover [Finite H] := A.L.coordinateCover A.realizes

theorem arithmetic_base : ArithmeticPiece A.field G.planeModel.F.affine :=
  arithmetic_of_defined A.base A.punctures

theorem arithmetic_cover [Finite H] : ArithmeticPiece A.field A.cover.total := by
  haveI : PathConnectedSpace (Model.of A.L.A.joint).Ω := A.L.path
  exact arithmetic_of_defined A.joint A.punctures

end KernelAt

theorem exists_level_kernel :
    ∃ C t : ℕ, ∀ (H : Type) [Group H] [Finite H] [TopologicalSpace H] [DiscreteTopology H]
      (ρ : M.LoopCompletion x →* H), Continuous ρ →
      ∃ A : hG.KernelAt hx ρ, finrank ℚ A.field ≤ C * Nat.card ρ.range ^ t := by
  obtain ⟨C,t,h⟩ := hG.polynomial_kernel_cover hx
  refine ⟨C,t,?_⟩
  intro H _ _ _ _ ρ hc
  obtain ⟨E,hE,L,hd,hp,hc,ha,hr,h₁,h₂,h₃⟩ := h H ρ hc
  letI := hE
  let A : hG.KernelAt hx ρ := ⟨E,L,hr,hp,hc,ha,h₁,h₂,h₃⟩
  exact ⟨A,(finrank_embedded E).le.trans hd⟩

theorem exists_dyadic_kernel :
    ∃ C t : ℕ, ∀ (r : ℕ) (V : Variation M r) (m : ℕ),
      ∃ A : hG.KernelAt hx (matrices (V.integerPiMatrices x) m),
        finrank ℚ A.field ≤ C * 2^(m*r^2*t) := by
  obtain ⟨C,t,h⟩ := hG.exists_level_kernel hx
  refine ⟨C,t,fun r V m => ?_⟩
  obtain ⟨A,hA⟩ := h _ _ (matrices_continuous (V.integerPiMatrices x) m)
  rw [pow_mul]
  exact ⟨A,hA.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (matrices_degree _ _) t))⟩

end
end ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic
