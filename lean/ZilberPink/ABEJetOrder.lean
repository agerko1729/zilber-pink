import ZilberPink.ABEJets
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Taylor coefficients and the order filtration

For a holomorphic germ the growth condition is equivalent to
vanishing of all lower Taylor terms, or of all lower derivatives
on lines through the origin.
-/

namespace ZilberPink.Coordinates.Jets

open Asymptotics Filter
open scoped Topology

variable {d j : ℕ} {f : Vec d → ℂ} {p : FormalMultilinearSeries ℂ (Vec d) ℂ}

theorem vanishing_iff_taylor (hf : HasFPowerSeriesAt f p 0) :
    f ∈ vanishingGerms d j ↔ ∀ k < j, ∀ v, p k (fun _ => v) = 0 := by
  constructor
  · intro h k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have hb : f =O[𝓝 0] fun t => ‖t‖^(k+1) :=
        vanishing_antitone (LinearMap.id : (Vec d → ℂ) →ₗ[ℂ] (Vec d → ℂ)) hk h
      have he (t) : p.partialSum (k+1) t = p k (fun _ => t) := by
        rw [FormalMultilinearSeries.partialSum,Finset.sum_range_succ,add_eq_right]
        exact Finset.sum_eq_zero fun i hi => ih i (Finset.mem_range.mp hi) ((Finset.mem_range.mp hi).trans hk) t
      have ht := hb.sub (hf.isBigO_sub_partialSum_pow (k+1))
      simp only [zero_add,he,sub_sub_cancel] at ht
      exact ht.continuousMultilinearMap_apply_eq_zero
  · intro h
    have he (t) : p.partialSum j t = 0 := Finset.sum_eq_zero fun k hk => h k (Finset.mem_range.mp hk) t
    change f =O[𝓝 0] fun t => ‖t‖^j
    simpa only [zero_add,he,sub_zero] using hf.isBigO_sub_partialSum_pow j

theorem line_derivative (hf : HasFPowerSeriesAt f p 0) (k : ℕ) (v : Vec d) :
    iteratedDeriv k (fun z : ℂ => f (z • v)) 0 = (k.factorial : ℂ) * p k (fun _ => v) := by
  let L := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  have hp : HasFPowerSeriesAt f p (L 0) := by rwa [map_zero]
  obtain ⟨r,hr⟩ := hp.compContinuousLinearMap
  have h := hr.factorial_smul 1 k
  change k.factorial • p k (fun _ => (1 : ℂ) • v) = iteratedDeriv k (fun z : ℂ => f (z • v)) 0 at h
  simpa only [one_smul,nsmul_eq_mul] using h.symm

theorem vanishing_iff_lines (hf : AnalyticAt ℂ f 0) :
    f ∈ vanishingGerms d j ↔ ∀ k < j, ∀ v, iteratedDeriv k (fun z : ℂ => f (z • v)) 0 = 0 := by
  obtain ⟨p,hp⟩ := hf
  rw [vanishing_iff_taylor hp]
  simp only [line_derivative hp,mul_eq_zero,Nat.cast_eq_zero,Nat.factorial_ne_zero,false_or]

end ZilberPink.Coordinates.Jets
