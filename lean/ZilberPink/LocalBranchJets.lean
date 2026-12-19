import ZilberPink.ABEJetGrid
import ZilberPink.LocalBranchTaylor

/-! # Order tests in any finite-dimensional parameter space -/

namespace ZilberPink.ComplexGerms.LocalBranch

open Coordinates Coordinates.Jets Filter Module Asymptotics
open scoped Topology
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → ℂ} {g : F → E} {j : ℕ}

def Deep (j : ℕ) (f : E → ℂ) : Prop := f =O[𝓝 0] fun t => ‖t‖^j

theorem Deep.comp (hf : Deep j f) (hg : AnalyticAt ℂ g 0) (he : g 0 = 0) : Deep j (f ∘ g) := by
  have hk : (fun t => ‖g t‖) =O[𝓝 0] fun t => ‖t‖ := by
    simpa only [he,sub_zero] using hg.differentiableAt.isBigO_sub.norm_left.norm_right
  exact (hf.comp_tendsto (he ▸ hg.continuousAt.tendsto)).trans (hk.pow j)

omit [NormedSpace ℂ E] in
theorem Deep.congr {f' : E → ℂ} (hf : Deep j f) (he : f =ᶠ[𝓝 0] f') : Deep j f' := hf.congr' he .rfl

theorem line_analytic (hf : AnalyticAt ℂ f 0) (v : E) : AnalyticAt ℂ (fun z : ℂ => f (z • v)) 0 :=
  hf.comp_of_eq (analyticAt_id.smul analyticAt_const) (zero_smul ℂ v)

variable [FiniteDimensional ℂ E]

private def equiv (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] :=
  (finBasis ℂ E).equivFun.toContinuousLinearEquiv.symm

private theorem deep_equiv : Deep j f ↔ (f ∘ equiv E) ∈ vanishingGerms (finrank ℂ E) j := by
  let e := equiv E
  change Deep j f ↔ Deep j (f ∘ e)
  refine ⟨fun h => h.comp (e.analyticAt _) (map_zero _),fun h => ?_⟩
  exact (h.comp (e.symm.analyticAt _) (map_zero _)).congr (Eventually.of_forall fun _ => congrArg f (e.apply_symm_apply _))

theorem Deep.line (hf : Deep j f) (ha : AnalyticAt ℂ f 0) (v : E) :
    (j:ℕ∞) ≤ analyticOrderAt (fun z : ℂ => f (z • v)) 0 := by
  have he := ha.comp_of_eq ((equiv E).analyticAt 0) ((equiv E).map_zero)
  have hh := (vanishing_iff_lines he).mp (deep_equiv.mp hf)
  refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (line_analytic ha v)).mpr fun i hi => ?_
  simpa only [Function.comp_apply,map_smul,ContinuousLinearEquiv.apply_symm_apply] using hh i hi ((equiv E).symm v)

theorem finite_lines (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (j : ℕ) :
    ∃ T : Finset E, ∀ f : E → ℂ, AnalyticAt ℂ f 0 → (Deep j f ↔ ∀ v ∈ T, (j:ℕ∞) ≤ analyticOrderAt (fun z : ℂ => f (z • v)) 0) := by
  classical
  let e := equiv E
  let u := fun v : Fin (finrank ℂ E) → Fin j => e (grid v)
  refine ⟨Finset.univ.image u,fun f hf => ⟨fun h v _ => h.line hf v,fun h => ?_⟩⟩
  rw [deep_equiv,vanishing_iff_grid (hf.comp_of_eq (e.analyticAt 0) e.map_zero)
    (ContinuousLinearMap.id ℂ _) Function.surjective_id]
  intro i hi v
  have ht := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (line_analytic hf (u v))).mp
    (h _ (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩)) i hi
  simpa only [Function.comp_apply,ContinuousLinearMap.id_apply,map_smul,u] using ht

theorem deep_iff (ha : AnalyticAt ℂ f 0) :
    Deep j f ↔ ∀ v, (j:ℕ∞) ≤ analyticOrderAt (fun z : ℂ => f (z • v)) 0 := by
  obtain ⟨T,hT⟩ := finite_lines E j
  exact ⟨fun h => h.line ha,fun h => (hT f ha).mpr fun v _ => h v⟩

end
end ZilberPink.ComplexGerms.LocalBranch
