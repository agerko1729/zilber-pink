import ZilberPink.PlaneBundleFrame
import ZilberPink.ACXEnds
import ZilberPink.ACXRational

/-!
# Clearing a meromorphic matrix on the projective line
-/

namespace ZilberPink.Coordinates.PlaneFlag

open Function Set Filter Fuchsian
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {F : ℂ → Mat r}

theorem finite_bad (hm : ∀ z, MeromorphicAt F z) (hi : MeromorphicAt (fun t : ℂ => F t⁻¹) 0) :
    {z | ¬ AnalyticAt ℂ F z}.Finite := by
  have ht : Tendsto (fun x : ℂ => x⁻¹) (cocompact ℂ) (𝓝 0) :=
    Metric.cobounded_eq_cocompact (α := ℂ) ▸ tendsto_inv₀_cobounded
  have hh : ∀ᶠ z : ℂ in cocompact ℂ, AnalyticAt ℂ F z := by
    filter_upwards [ht.eventually (eventually_nhdsWithin_iff.mp hi.eventually_analyticAt),
      (isCompact_singleton (x := (0:ℂ))).compl_mem_cocompact] with t hg hn
    simpa only [Function.comp_def,id_eq,inv_inv] using (hg (inv_ne_zero hn)).comp (analyticAt_id.inv hn)
  obtain ⟨K,hK,hc⟩ := mem_cocompact'.mp hh
  let U := fun z => {t | ¬ AnalyticAt ℂ F t → t = z}
  have hu (z : ℂ) : U z ∈ 𝓝 z := by
    filter_upwards [eventually_nhdsWithin_iff.mp (hm z).eventually_analyticAt] with t ht he
    exact not_ne_iff.mp fun hn => he (ht hn)
  obtain ⟨C,_,hC⟩ := hK.elim_nhds_subcover U fun z _ => hu z
  apply C.finite_toSet.subset
  intro t he
  obtain ⟨z,hz,ht⟩ := mem_iUnion₂.mp (hC (hc he))
  rwa [ht he]

abbrev PolMat (r : ℕ) := Matrix (Fin r) (Fin r) (Polynomial ℂ)

def evaluate (B : PolMat r) (z : ℂ) : Mat r := B.map (Polynomial.evalRingHom z)

theorem evaluate_det (B : PolMat r) (z : ℂ) : (evaluate B z).det = B.det.eval z :=
  ((Polynomial.evalRingHom z).map_det B).symm

theorem rational_numerator (hm : ∀ z, MeromorphicAt F z) (hi : MeromorphicAt (fun t : ℂ => F t⁻¹) 0) :
    ∃ (B : PolMat r), ∀ᶠ z in cofinite, ∃ c : ℂ, c ≠ 0 ∧ evaluate B z = c • F z := by
  classical
  let P := (finite_bad hm hi).toFinset
  have ha : ∀ z ∉ P, AnalyticAt ℂ F z := fun z hz => not_not.mp fun hn =>
    hz ((finite_bad hm hi).mem_toFinset.mpr hn)
  obtain ⟨N,hN⟩ := rational_of_power_bounds ha (fun z _ => powerBoundAt_of_meromorphic (hm z))
    (powerBoundInfinity_of_inv (powerBoundAt_of_meromorphic hi))
  let L (i j : Fin r) : Mat r →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  choose B hB using fun i j => hN (L i j)
  refine ⟨B,?_⟩
  filter_upwards [P.eventually_cofinite_notMem] with z hz
  have hn := pow_ne_zero N ((poles_ne_zero P z).mpr hz)
  refine ⟨poles P z ^ N,hn,?_⟩
  ext i j
  exact ((eq_div_iff hn).mp (hB i j z hz)).symm.trans (mul_comm _ _)

end
end ZilberPink.Coordinates.PlaneFlag
