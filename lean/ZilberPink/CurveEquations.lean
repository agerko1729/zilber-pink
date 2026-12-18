import ZilberPink.PatchProjection

/-!
# Analytic equations for the image germ of a curve

Prepare the graph of a nonconstant holomorphic arc in the
arc parameter. The projected zero set gives its image germ.
All roots in the patch approach the central parameter.
-/

namespace ZilberPink.ComplexGerms

open Coordinates Filter Module Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {c : ℂ → E}

theorem exists_zerosAt_of_curve (hc : AnalyticAt ℂ c 0) (hn : ∃ᶠ z in 𝓝 0, c z ≠ c 0) :
    ∃ S, ZerosAt S (c 0) ∧ 𝓝[S] (c 0) = map c (𝓝 0) := by
  classical
  let e := (finBasis ℂ E).equivFun.toContinuousLinearEquiv
  let k := finrank ℂ E
  let x := e (c 0)
  let T := {u : Vec k × ℂ | e (c u.2) = u.1}
  let f := fun (i : Fin k) (u : Vec k × ℂ) => e (c u.2) i - u.1 i
  have hz : ZerosAt T (x, 0) := by
    have ha : AnalyticAt ℂ (fun u : Vec k × ℂ => e (c u.2) - u.1) (x, 0) :=
      ((e.analyticAt _).comp (hc.comp_of_eq analyticAt_snd rfl)).sub analyticAt_fst
    refine ⟨Finset.univ.image f, ?_, .of_forall fun u => ?_⟩
    · intro g hg
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hg
      exact analyticAt_pi_iff.mp ha i
    simp only [Finset.forall_mem_image, Finset.mem_univ, forall_true_left, f, sub_eq_zero]
    exact funext_iff
  have hv := Weierstrass.vertical_of_equations hz (hn.mono fun z h => by
    change e (c (0 + z)) ≠ e (c 0)
    rw [zero_add]
    exact e.injective.ne h)
  obtain ⟨I, hI, a, _⟩ := hv.zero_patch hz univ_mem
  letI := hI
  let S := e ⁻¹' a.projection
  refine ⟨S, a.zeros.preimage (e.analyticAt _) rfl, le_antisymm ?_ ?_⟩
  · intro U hU
    change ∀ᶠ z in 𝓝 (0 : ℂ), c z ∈ U at hU
    have hall := Weierstrass.eventually_all_roots a.analytic a.center
      ((continuous_snd.tendsto (x, (0 : ℂ))).eventually hU)
    have he := (e.continuous.tendsto (c 0)).eventually (a.eq.and hall)
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [he] with y hy hm
    obtain ⟨z, hu, h⟩ := hm
    have heq : c z = y := e.injective h
    have hr := ((hy.1 z).mp (by simpa only [zero_add] using And.intro h hu)).1
    exact heq ▸ hy.2 z hr
  · refine tendsto_nhdsWithin_iff.mpr ⟨hc.continuousAt, ?_⟩
    filter_upwards [a.near] with z hz
    exact ⟨z, hz, rfl⟩

end ZilberPink.ComplexGerms
