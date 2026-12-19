import ZilberPink.PeriodSymmetryDetect

/-!
# Detecting integral symmetries by selecting classes over the base
-/

namespace ZilberPink.Coordinates.PeriodSymmetry

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix
variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open Variation Tensor Twist
variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) (A : Set (RationalChange r)) (hQ : ∀ i, V.Q i = Q)

def stable :=
  ∀ (i j x : X) (hi : x ∈ V.patch i) (hj : x ∈ V.patch j),
    ∀ e ∈ A, V.transition hi hj * e * (V.transition hi hj)⁻¹ ∈ A

def selection (K : ℕ) : Set ((V.tensorVariation 2 1).BoundedClass K) :=
  {p | ∃ u, Detects V.weight V.label (V.Q p.chart) A u ∧ proj 2 1 V.weight u = p.v}

include hQ in
theorem selection_step (hs : stable V A) {K : ℕ} (p q : (V.tensorVariation 2 1).BoundedClass K)
    (h : (V.tensorVariation 2 1).ClassStep K p q) (hp : p ∈ selection V A K) : q ∈ selection V A K := by
  obtain ⟨u,hu,he⟩ := hp
  rcases h with ⟨hc,hv⟩ | ⟨hx,hv⟩
  · exact ⟨u,hc ▸ hu,he.trans hv⟩
  have hq : p.x ∈ V.patch q.chart := hx.symm ▸ q.mem
  have hi : V.transition hq p.mem ∈ isometries Q := by
    intro v w
    simpa only [hQ] using V.isometry _ _ _ hq p.mem v w
  rw [hQ] at hu
  have ha := hu.change _ hi (hs _ _ _ hq p.mem)
  refine ⟨_,by rwa [hQ],?_⟩
  rw [← rep_mulVec,he,show (V.transition hq p.mem).l = (V.change q.chart p.chart p.x).map (Int.castRingHom ℂ) from rfl,← map_liftRep]
  exact hv
end
end ZilberPink.Coordinates.PeriodSymmetry
