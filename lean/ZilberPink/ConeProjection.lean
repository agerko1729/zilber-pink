import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import ZilberPink.AnalyticCone

/-!
# Projection of a cone along a missing direction

Avoidance of the vertical direction in the closure gives a linear
height bound on the fibers. No vertical line over a nonzero base
point can contain an open set of an analytic cone. Rescaling to
the unit sphere makes local cardinality bounds uniform.
-/

namespace ZilberPink.Coordinates

open ComplexGerms Filter Metric Set
open scoped Topology

variable {d : ℕ} {S : Set (Vec d × ℂ)} {L : Vec d → Finset ℂ}

/-- Normalize the last coordinate to one and use the open
neighborhood of the vertical direction missing the cone. -/
theorem cone_height_bound (hs : ∀ u ∈ S, ∀ a : ℂ, a ≠ 0 → a • u ∈ S)
    (hv : (0, 1) ∉ closure S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ S, ‖u.2‖ ≤ C * ‖u.1‖ := by
  have ht : Continuous (fun x : Vec d => (x, (1 : ℂ))) := continuous_id.prodMk continuous_const
  have hn : ∀ᶠ x in 𝓝 (0 : Vec d), (x, (1 : ℂ)) ∉ closure S :=
    (ht.tendsto 0).eventually (isClosed_closure.isOpen_compl.mem_nhds hv)
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨ε⁻¹, (inv_pos.mpr hε).le, ?_⟩
  rintro ⟨x, z⟩ hx
  by_cases hz : z = 0
  · simp only [hz, norm_zero]
    positivity
  have hmem : (z⁻¹ • x, 1) ∈ S := by
    have h := hs (x, z) hx z⁻¹ (inv_ne_zero hz)
    change (z⁻¹ • x, z⁻¹ * z) ∈ S at h
    rwa [inv_mul_cancel₀ hz] at h
  have hle : ε ≤ ‖z⁻¹ • x‖ := le_of_not_gt fun hh =>
    he (mem_ball_zero_iff.mpr hh) (subset_closure hmem)
  rw [norm_smul, norm_inv, inv_mul_eq_div, le_div_iff₀ (norm_pos_iff.mpr hz)] at hle
  rw [inv_mul_eq_div, le_div_iff₀ hε, mul_comm]
  exact hle

private theorem zeros_interior_eq_empty {T : Set ℂ} (h : ∀ z, ZerosAt T z) (hn : T ≠ univ) :
    interior T = ∅ := by
  have hc : IsClosed (interior T) := by
    apply isClosed_of_closure_subset
    intro z hz
    obtain ⟨F, ha, he⟩ := h z
    have hana : ∀ᶠ w in 𝓝 z, ∀ f ∈ F, AnalyticAt ℂ f w :=
      (eventually_all_finset _).mpr fun f hf => (ha f hf).eventually_analyticAt
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (he.and hana)
    obtain ⟨w, hw, hw'⟩ := ((mem_closure_iff_frequently.mp hz).and_eventually (ball_mem_nhds _ hε)).exists
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [ball_mem_nhds z hε] with y hy
    apply (hsub hy).1.mpr
    intro f hf
    have ha' : AnalyticOnNhd ℂ f (ball z ε) := fun _ h' => (hsub h').2 f hf
    have hzero : f =ᶠ[𝓝 w] 0 := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hw, isOpen_ball.mem_nhds hw'] with t ht ht'
      exact (hsub ht').1.mp ht f hf
    exact ha'.eqOn_zero_of_preconnected_of_eventuallyEq_zero (isConnected_ball hε).isPreconnected hw' hzero hy
  exact (isClopen_iff.mp ⟨hc, isOpen_interior⟩).resolve_right fun he =>
    hn (eq_univ_of_forall fun x => interior_subset (he.symm ▸ mem_univ x))

/-- On every vertical line above a nonzero center the complement
accumulates at every point. -/
theorem AnalyticCone.frequently_notMem_line {T : Set (Vec (d + 1))} (h : AnalyticCone T)
    (e : (Vec d × ℂ) ≃L[ℂ] Vec (d + 1)) (hv : e (0, 1) ∉ T) {x : Vec d} (hx : x ≠ 0) (w : ℂ) :
    ∃ᶠ z in 𝓝 (0 : ℂ), e (x, w + z) ∉ T := by
  let A := e ⁻¹' T
  have hs : ∀ u ∈ A, ∀ a : ℂ, a ≠ 0 → a • u ∈ A := by
    intro u hu a _
    change e (a • u) ∈ T
    rw [map_smul]
    exact h.smul_mem _ hu a
  have ha : (0, 1) ∉ closure A := by
    rw [(h.isClosed.preimage e.continuous).closure_eq]
    exact hv
  obtain ⟨C, hC, hb⟩ := cone_height_bound hs ha
  let g := fun z : ℂ => e (x, w + z)
  have hg (z : ℂ) : AnalyticAt ℂ g z :=
    (e.toContinuousLinearMap.analyticAt _).comp (analyticAt_const.prod (analyticAt_const.add analyticAt_id))
  have hn (z : ℂ) : g z ≠ 0 := fun hz => hx (congrArg Prod.fst (e.map_eq_zero_iff.mp hz))
  have he (z : ℂ) : ZerosAt (g ⁻¹' T) z := (h.equations _ (hn z)).preimage (hg z) rfl
  have hp : g ⁻¹' T ≠ univ := by
    intro hu
    let r := C * ‖x‖ + 1
    have hr : 0 ≤ r := by dsimp [r]; positivity
    have hm : (r : ℂ) - w ∈ g ⁻¹' T := by rw [hu]; exact mem_univ _
    change (x, w + ((r : ℂ) - w)) ∈ A at hm
    rw [add_sub_cancel] at hm
    have hr' := hb _ hm
    rw [Complex.norm_real, Real.norm_of_nonneg hr] at hr'
    exact (lt_add_one (C * ‖x‖)).not_ge hr'
  by_contra! hh
  have h₀ : (0 : ℂ) ∈ interior (g ⁻¹' T) := mem_interior_iff_mem_nhds.mpr hh
  rw [zeros_interior_eq_empty he hp] at h₀
  exact h₀

variable (hs : ∀ u ∈ S, ∀ a : ℂ, a ≠ 0 → a • u ∈ S)
  (hL : ∀ x ≠ 0, ∀ z, z ∈ L x ↔ (x, z) ∈ S) {x : Vec d} {a : ℂ}

include hs hL

theorem cone_fiber_smul (hx : x ≠ 0) (ha : a ≠ 0) :
    L (a • x) = (L x).image (fun z => a * z) := by
  ext z
  rw [hL _ (smul_ne_zero ha hx), Finset.mem_image]
  constructor
  · intro hz
    have he := hs _ hz a⁻¹ (inv_ne_zero ha)
    change (a⁻¹ • a • x, a⁻¹ * z) ∈ S at he
    rw [inv_smul_smul₀ ha] at he
    exact ⟨a⁻¹ * z, (hL x hx _).mpr he, mul_inv_cancel_left₀ ha z⟩
  · rintro ⟨w, hw, rfl⟩
    exact hs _ ((hL x hx _).mp hw) a ha

theorem cone_fiber_card_smul (hx : x ≠ 0) (ha : a ≠ 0) : (L (a • x)).card = (L x).card := by
  rw [cone_fiber_smul hs hL hx ha]
  exact Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ ha h)

/-- Only local bounds off the origin are needed. The fiber assigned
at the origin plays no role. -/
theorem cone_fiber_card_bound (hb : ∀ x ≠ 0, ∃ n, ∀ᶠ y in 𝓝 x, (L y).card ≤ n) :
    ∃ N, ∀ x ≠ 0, (L x).card ≤ N := by
  let W := fun n : ℕ => interior {y | (L y).card ≤ n}
  have hcov : sphere (0 : Vec d) 1 ⊆ ⋃ n, W n := by
    intro x hx
    have hx' : x ≠ 0 := by rintro rfl; simp at hx
    obtain ⟨n, hn⟩ := hb x hx'
    exact mem_iUnion.mpr ⟨n, mem_interior_iff_mem_nhds.mpr hn⟩
  obtain ⟨F, hF⟩ := (isCompact_sphere _ _).elim_finite_subcover W (fun _ => isOpen_interior) hcov
  refine ⟨F.sup id, fun x hx => ?_⟩
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  let a := (‖x‖ : ℂ)⁻¹
  have ha : a ≠ 0 := inv_ne_zero (by exact_mod_cast hn)
  have he : a • x ∈ sphere (0 : Vec d) 1 := by
    apply mem_sphere_zero_iff_norm.mpr
    simp [norm_smul, a, hn]
  obtain ⟨n, hnF, hle⟩ := mem_iUnion₂.mp (hF he)
  rw [← cone_fiber_card_smul hs hL hx ha]
  have hmem : a • x ∈ {y | (L y).card ≤ n} := interior_subset hle
  exact le_trans hmem (Finset.le_sup (f := id) hnF)

end ZilberPink.Coordinates
