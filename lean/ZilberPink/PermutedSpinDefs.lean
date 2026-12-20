import ZilberPink.SpinJetDisk
import ZilberPink.AVEmbedding
import ZilberPink.MTQuotient

/-! A polarized ternary block of a weight-zero system in a single marking. -/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open AffineLine PlaneVariation
variable {r : ℕ} {P : Finset ℂ}

structure Block (r : ℕ) where
  proj : MTQuotient r 3
  Q : Square 3 ℚ

namespace Block

variable (L : Block r) (W : Variation (model P) r) (i : Space P)

def image : Submodule ℂ (Vec r) := L.proj.sectionMap.mulVecLin.range

def atFrame (a : Fin 3 → ℤ) (H : Mat 3) (t : ℂ) : Prop :=
  Polarized 0 a L.Q H ∧ WeightZeroMap L.proj.q W.label (W.H i (line P t)) a H ∧
    WeightZeroMap L.proj.sectionMap a H W.label (W.H i (line P t))

def Live (v : ℂ → Vec 3) (x : ℂ) : Prop :=
  ∃ (a : Fin 3 → ℤ) (H : ℂ → Mat 3), MovingRay a L.Q (H x) v x ∧
    ∀ᶠ t in 𝓝 x, L.atFrame W i a (H t) t ∧ v t ≠ 0 ∧ v t ∈ piece a (H t) 1

def Traceless (D : Mat r) : Prop :=
  MapsTo D.mulVec L.image L.image ∧ (L.proj.l D).trace = 0

def Identifies (T : Block r) (R : RationalChange r) (e : RationalChange 3) : Prop :=
  R.l * L.proj.sectionMap = T.proj.sectionMap * e.l ∧ T.proj.q * R.l = e.l * L.proj.q ∧
    ∀ v u, pairing T.Q (e.l.mulVec v) (e.l.mulVec u) = pairing L.Q v u

end Block

structure Blocks (W : Variation (model P) r) (ι : Type) [Fintype ι] where
  part : ι → Block r
  disjoint : ∀ j k, j ≠ k → (part j).proj.q * (part k).proj.sectionMap = 0
  total : ∑ j, (part j).proj.sectionMap * (part j).proj.q = 1
  change : ∀ i i' x (hi : x ∈ W.patch i) (hi' : x ∈ W.patch i') k,
    ∃ j e, (part j).Identifies (part k) (W.transition hi' hi) e

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
