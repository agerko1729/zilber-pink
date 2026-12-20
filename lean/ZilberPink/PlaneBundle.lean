import ZilberPink.ACHFlag

/-!
# Holomorphic frames on the affine plane of a projective line
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open scoped Matrix.Norms.Elementwise

namespace PlaneBundle

/-- Columns of each matrix are a basis on its patch. The ambient
identifications of fibers with coordinate space need not be continuous.
The last field provides a preferred chart near infinity. -/
structure Atlas (r : ℕ) where
  ι : Type
  U : ι → Set ℂ
  opened : ∀ i, IsOpen (U i)
  covers : ∀ z, ∃ i, z ∈ U i
  B : ι → ℂ → Mat r
  basis : ∀ i z, z ∈ U i → (B i z).det ≠ 0
  transition : ∀ i j z, z ∈ U i → z ∈ U j → AnalyticAt ℂ (fun t => (B i t)⁻¹ * B j t) z
  last : ι
  exterior : ∃ R : ℝ, ∀ z, R < ‖z‖ → z ∈ U last

namespace Atlas
variable {r : ℕ} (A : Atlas r)

def coord (i : A.ι) (s : ℂ → Vec r) (z : ℂ) : Vec r := ((A.B i z)⁻¹).mulVec (s z)

def Holomorphic (s : ℂ → Vec r) := ∀ i z, z ∈ A.U i → AnalyticAt ℂ (A.coord i s) z

def PolynomialGrowth (s : ℂ → Vec r) := ∃ (d : ℕ) (R C : ℝ),
  ∀ z, R < ‖z‖ → ‖A.coord A.last s z‖ ≤ C * ‖z‖^d

end Atlas

end PlaneBundle
end
end ZilberPink.Coordinates
