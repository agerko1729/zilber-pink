import ZilberPink.EulerSystem
import ZilberPink.LieDescentEquation

/-!
# Arithmeticity of the coefficient matrices
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

open HodgeSum Fuchsian

theorem affineSystem_equivariant {c d : ℂ} (hc : IsAlgebraic ℚ c) (hd : IsAlgebraic ℚ d)
    (σ : ArithmeticAut) (z : ℂ) :
    affineSystem c d (σ z) = (affineSystem c d z).map σ.toRingHom := by
  ext i j
  change affineSystem c d (σ z) i j = σ (affineSystem c d z i j)
  fin_cases i <;> fin_cases j <;>
    simp [affineSystem,residueZero,residueOne,σ.fix hc,σ.fix hd,map_ofNat]

private theorem adjoint_map {r s : ℕ} (E : IntegralEmbedding (r*r) s) (F : Mat r) (σ : ArithmeticAut) :
    (E.L * EndHodge.ad F * E.A).map σ.toRingHom = E.L * EndHodge.ad (F.map σ.toRingHom) * E.A := by
  let f := σ.toRingHom
  have hL : E.L.map f = E.L := by ext; simp [IntegralEmbedding.L]
  have hA : E.A.map f = E.A := E.rational_A σ.toRingEquiv
  have hI : (1 : Mat r).map f = 1 := by simp
  change (E.L * _ * E.A).map f = _
  unfold EndHodge.ad
  rw [Matrix.map_mul,Matrix.map_mul,hL,hA,Matrix.map_sub _ f.map_sub,EndHodge.pair_map,EndHodge.pair_map,hI]

theorem movingSystem_equivariant {s : ℕ} (E : IntegralEmbedding ((2+2)*(2+2)) s) (P : Finset ℂ)
    {a b c d : ℂ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) (hc : IsAlgebraic ℚ c) (hd : IsAlgebraic ℚ d) :
    Equivariant P (movingSystem E a b c d) := by
  intro σ z _
  change movingSystem E a b c d (σ z) = (movingSystem E a b c d z).map σ.toRingHom
  unfold movingSystem
  rw [adjoint_map,pairSystem,pairSystem,block_map,affineSystem_equivariant ha hb,affineSystem_equivariant hc hd]

end
end ZilberPink.Legendre
