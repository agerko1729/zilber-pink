import ZilberPink.EllipticMotionRow

/-!
# Countably many endpoint germs determine countably many matrices with fixed determinant square
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open Infinitesimal Matrix PathCover DiskFlow LogDegree OrbitDescent.Jet PlaneVariation FilteredLine.LineJet
namespace EllipticMotion
variable {x u : ℂ} {P : Finset ℂ} {σ : ArithmeticAut}

open ProjectiveBranches

theorem scalar_fourth {M N : Mat 2} (hm : M.det^2 = 1) (hn : N.det^2 = 1) {c : ℂ}
    (he : N = c • M) : c^4 = 1 := by
  rw [he,det_smul,Fintype.card_fin,mul_pow,hm,mul_one,← pow_mul] at hn
  exact hn

def fiber (b : ℂ → ℂ) (u : ℂ) (f : Row) : Set (Mat 2) :=
  {M | M.det^2 = 1 ∧ Agrees u (turn (vector b) M) f}

theorem countable_fiber {b : ℂ → ℂ} (hc : ContinuousAt b u) (h₀ : b u = 0)
    (hn : ∃ᶠ t in 𝓝 u, b t ≠ 0) {f : Row} (hf : ContinuousAt f u) (hF : f u ≠ 0) :
    (fiber b u f).Countable := by
  rcases (fiber b u f).eq_empty_or_nonempty with he|⟨M,hm,hM⟩
  · rw [he];exact countable_empty
  have hN : M.det ≠ 0 := by intro h;rw [h,zero_pow (by decide)] at hm;exact zero_ne_one hm
  apply ((Algebraic.countable ℚ ℂ).image (fun c => c • M)).mono
  rintro N ⟨ht,hT⟩
  obtain ⟨c,he⟩ := scalar_of_turn hc h₀ hn hN (hM.trans hT.symm hf hF)
  refine ⟨c,?_,he.symm⟩
  apply IsAlgebraic.of_pow (n:=4) (by decide)
  rw [scalar_fourth hm ht he]
  exact isAlgebraic_one
end EllipticMotion
end
end ZilberPink.Fuchsian
