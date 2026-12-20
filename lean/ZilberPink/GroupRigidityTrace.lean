import ZilberPink.GroupRigidityKilling
import ZilberPink.GroupRigidityLocal
import ZilberPink.GroupRigidityCircuit

/-! Scott rigidity for representations by automorphisms of the moving semisimple Lie algebra. -/

namespace ZilberPink.GroupRigidity

open Set Filter Function Matrix Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open Fuchsian.Physical

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {m : ℕ}
    {M : ProjectiveModel X m} {V : Variation M r} {hs : M.Smooth} {z : X} (D : V.MonodromySplit hs z)
variable {G : Type} [Group G] {n : ℕ} {b : Fin n → G} (c : Scott.Circuit b)
    (ρ : G →* Mat D.s) (hρ : ∀ g, ρ g ∈ D.E.bracketGroup)

include hρ in
theorem cocycle (δ : ArithmeticDerivation) :
    ∃ u : G → Vec D.s, (∀ g, D.E.adjointMap ℂ (u g) = δ.logMatrix (ρ g)) ∧
      ∀ g h, u (g*h) = u g + (ρ g).mulVec (u h) := by
  choose u hu using fun g => (D.existsUnique_inner _ (logMatrix_derives D.E δ (hρ g))).exists
  refine ⟨u,hu,fun g h => D.adjointMap_injective ℂ ?_⟩
  rw [map_add,adjoint_conjugate _ (hρ g),hu,hu,hu,map_mul,δ.logMatrix_mul (hρ h).1]

include c hρ in
theorem algebraic_trace (hk : ∀ x, (∀ g, (ρ g).mulVec x = x) → x = 0)
    (hr : ∑ i, (ρ (b i)-1).rank ≤ 2 * D.s)
    (hl : ∀ i, ∃ B : Mat D.s, B.det ≠ 0 ∧ (∀ j k, IsAlgebraic ℚ (B j k)) ∧ Similar (ρ (b i)) B)
    (g : G) : IsAlgebraic ℚ (ρ g).trace := by
  apply ArithmeticDerivation.detects
  intro δ
  obtain ⟨u,hu,he⟩ := cocycle D ρ hρ δ
  have hi (i) : ∃ x, u (b i) = x - (ρ (b i)).mulVec x := by
    obtain ⟨B,hB,ha,hs⟩ := hl i
    obtain ⟨L,hL⟩ := local_coboundary δ hs hB ha
    exact project_coboundary D (hρ (b i)) ((hu _).trans hL)
  obtain ⟨x,hx⟩ := c.coboundary ρ u he hk (dual_fixed_zero D ρ hρ hk) hr hi
  refine trace_killed δ (B:=D.E.adjointMap ℂ x) (hρ g).1 ?_
  rw [←hu,hx,map_sub,adjoint_conjugate _ (hρ g)]

end
end ZilberPink.GroupRigidity
