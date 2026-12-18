import ZilberPink.FlagOrbitDerivative
import ZilberPink.HorizontalRank
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Lower semicontinuity of the differential rank of a flag

In a holomorphic frame the filtration-lowering entries of the
derivative depend continuously on the center. Vectors giving
independent projected directions remain independent nearby.
-/

namespace ZilberPink.Coordinates

open Filter Module
open scoped Topology

variable {d r : ℕ} (a : Fin r → ℤ) {F : Vec d → Mat r}

theorem rank_frameDerivative_eq_flagRank (h₀ : (F 0).det ≠ 0) :
    Filtered.rank (parabolicSpace a (F 0)) (frameDerivative F).range = flagRank a F := by
  rw [rank_eq_finrank_lowerCoordinates a h₀, ← LinearMap.range_comp]
  have he : (lowerCoordinates a (F 0)).comp (frameDerivative F) = flagDerivative a F := by
    apply LinearMap.ext
    intro v
    exact lowerCoordinates_tangent h₀ v
  rw [he]
  rfl

private theorem continuousAt_flagDerivative (hf : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0)
    (h₀ : (F 0).det ≠ 0) (v : Vec d) :
    ContinuousAt (fun x => flagDerivative a (fun t => F (x + t)) v) 0 := by
  apply continuousAt_pi.mpr
  intro ij
  let i := ij.val.1
  let j := ij.val.2
  have he (x : Vec d) : flagDerivative a (fun t => F (x + t)) v ij =
      ∑ l, (F x)⁻¹ i l * fderiv ℂ (fun t => F t l j) x v := by
    change ∑ l, (F (x + 0))⁻¹ i l * fderiv ℂ (fun t => F (x + t) l j) 0 v = _
    rw [add_zero]
    apply Finset.sum_congr rfl
    intro l _
    rw [fderiv_comp_add_left (f := fun t => F t l j), add_zero]
  simp_rw [he]
  exact tendsto_finsetSum _ fun l _ => (analytic_inverse_frame hf h₀ i l).continuousAt.mul
    ((hf l j).fderiv.continuousAt.clm_apply continuousAt_const)

theorem eventually_flagRank_le (hf : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0)
    (h₀ : (F 0).det ≠ 0) :
    ∀ᶠ x in 𝓝 0, flagRank a F ≤ flagRank a (fun t => F (x + t)) := by
  let D := flagDerivative a F
  let E := fun x => flagDerivative a (fun t => F (x + t))
  let b := finBasis ℂ D.range
  choose v hv using fun i => (b i).property
  have hi : LinearIndependent ℂ (fun i => E 0 (v i)) := by
    have he : (fun i => E 0 (v i)) = D.range.subtype ∘ b := by
      funext i
      simpa only [E, zero_add, D, Function.comp_apply, Submodule.subtype_apply] using hv i
    rw [he]
    exact b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hc : ContinuousAt (fun x i => E x (v i)) 0 :=
    continuousAt_pi.mpr fun i => continuousAt_flagDerivative a hf h₀ (v i)
  filter_upwards [hc.tendsto.eventually (isOpen_setOf_linearIndependent.mem_nhds hi)] with x hx
  have hl : LinearIndependent ℂ (fun i => (E x).rangeRestrict (v i)) :=
    LinearIndependent.of_comp (E x).range.subtype hx
  simpa only [Fintype.card_fin, flagRank] using hl.fintype_card_le_finrank

end ZilberPink.Coordinates
