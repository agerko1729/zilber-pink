import ZilberPink.PlaneBundleExistence
import ZilberPink.PlaneBundleDegrees
import ZilberPink.ACXEnds

/-!
# Polynomially growing sections through arbitrary prescribed fiber values
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open scoped Matrix.Norms.Elementwise

namespace PlaneBundle

namespace Atlas

variable {r : ℕ} {A : Atlas r} {f : ℂ → Vec r}

theorem RegularSection.growth (h : A.RegularSection f) : A.PolynomialGrowth f := by
  have ht (j : Fin r) : Fuchsian.PowerBoundInfinity (fun t => A.coord A.last f t j) :=
    Fuchsian.powerBoundInfinity_of_inv (Fuchsian.powerBoundAt_of_meromorphic (h.2 j))
  choose n c a hc ha using ht
  obtain ⟨N,hN⟩ := Finite.bddAbove_range n
  obtain ⟨C,hC⟩ := Finite.bddAbove_range c
  obtain ⟨R,hR⟩ := Finite.bddAbove_range a
  refine ⟨N,max 1 R,max C 0,fun z hz => (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_⟩
  have h₁ : 1 ≤ ‖z‖ := (le_max_left _ _).trans hz.le
  have h₂ := (hR (mem_range_self i)).trans ((le_max_right _ _).trans hz.le)
  exact (ha i z h₂).trans (mul_le_mul ((hC (mem_range_self i)).trans (le_max_left _ _))
    (pow_le_pow_right₀ h₁ (hN (mem_range_self i))) (by positivity) (le_max_right _ _))

theorem interpolate (A : Atlas r) (x : ℂ) (v : Vec r) :
    ∃ s : ℂ → Vec r, s x = v ∧ A.Holomorphic s ∧ A.PolynomialGrowth s := by
  obtain ⟨F⟩ := A.exists_frame
  let w := ((F.F x)⁻¹).mulVec v
  have hs := F.regular.combine w
  refine ⟨fun t => (F.F t).mulVec w,?_,hs.1,hs.growth⟩
  dsimp only [w]
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (F.basis x)),Matrix.one_mulVec]

end Atlas

end PlaneBundle
end
end ZilberPink.Coordinates
