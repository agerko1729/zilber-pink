import ZilberPink.UpperChartsEuler
import ZilberPink.TransvectionBlock
import ZilberPink.MIAction

/-!
# Residues of two elliptic systems on an adjoint lattice
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

open HodgeSum Fuchsian
open scoped Matrix.Norms.Frobenius

variable {s : ℕ} (E : IntegralEmbedding ((2+2)*(2+2)) s)

def affineSystem (p q z : ℂ) : Mat 2 := (z-p)⁻¹ • residueZero + (z-q)⁻¹ • residueOne

def pairSystem (a b c d z : ℂ) : Mat (2+2) := block (affineSystem a b z) (affineSystem c d z)

def movingSystem (a b c d z : ℂ) : Mat s := E.L * EndHodge.ad (pairSystem a b c d z) * E.A

def LL (X : Mat 2) : Mat (2+2) := block X (0 : Mat 2)
def RR (X : Mat 2) : Mat (2+2) := block (0 : Mat 2) X

theorem pairSystem_residues (a b c d z : ℂ) :
    pairSystem a b c d z = ((z-a)⁻¹ • LL residueZero + (z-b)⁻¹ • LL residueOne) +
      ((z-c)⁻¹ • RR residueZero + (z-d)⁻¹ • RR residueOne) := by
  let L := Transvection.blocks 2 2
  have he : (affineSystem a b z,affineSystem c d z) =
      ((z-a)⁻¹ • (residueZero,(0 : Mat 2)) + (z-b)⁻¹ • (residueOne,(0 : Mat 2))) +
      ((z-c)⁻¹ • ((0 : Mat 2),residueZero) + (z-d)⁻¹ • ((0 : Mat 2),residueOne)) := by
    apply Prod.ext <;> simp [affineSystem]
  change L (affineSystem a b z,affineSystem c d z) = _
  rw [he,map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul]
  rfl

theorem movingSystem_residues (a b c d z : ℂ) :
    movingSystem E a b c d z = ((z-a)⁻¹ • E.ad (LL residueZero) + (z-b)⁻¹ • E.ad (LL residueOne)) +
      ((z-c)⁻¹ • E.ad (RR residueZero) + (z-d)⁻¹ • E.ad (RR residueOne)) := by
  rw [movingSystem,← E.ad_apply,pairSystem_residues,map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul]

theorem movingSystem_logCoefficients (P : Finset ℂ) (a b c d : ℂ) :
    LogCoefficients P (movingSystem E a b c d) := by
  rw [show movingSystem E a b c d = _ from funext (movingSystem_residues E a b c d)]
  exact ((LogCoefficients.pole a _).add (LogCoefficients.pole b _)).add
    ((LogCoefficients.pole c _).add (LogCoefficients.pole d _))

end
end ZilberPink.Legendre
