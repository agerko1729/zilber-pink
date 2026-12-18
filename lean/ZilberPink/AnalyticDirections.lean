import Mathlib.Analysis.Analytic.Order
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import ZilberPink.AnalyticZeroSections

/-!
# A direction of finite order at every point

For a nontrivial holomorphic function on a connected open set,
the directions of complex line germs contained in its zero set
form a meagre set. On disks of fixed radius, the centers and
directions obey a common family of holomorphic equations. A
nonmeagre projection would give a holomorphic choice of centers
on an open set of directions. Translating along each line by the
same small complex parameter then gives an open set of zeros.
-/

namespace ZilberPink.Coordinates

open Filter Module Set Metric
open scoped Topology

variable {n d : ℕ} {U : Set (Vec n)} {f : Vec n → ℂ}

private theorem exists_regular_shift (D : Vec n →L[ℂ] Vec n) {S : Set ℂ} (hS : S ∈ 𝓝 0) :
    ∃ z ∈ S, (D + z • ContinuousLinearMap.id ℂ (Vec n)).range = ⊤ := by
  let A : Module.End ℂ (Vec n) := - D.toLinearMap
  obtain ⟨z, hz, hn⟩ := (infinite_of_mem_nhds (0 : ℂ) hS).exists_notMem_finite A.finite_hasEigenvalue
  refine ⟨z, hz, LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective ?_)⟩
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  change D v + z • v = 0 at hv
  by_contra h
  apply hn
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
  exact ⟨Module.End.mem_eigenspace_iff.mpr (neg_eq_of_add_eq_zero_right hv), h⟩

private theorem isMeagre_line_projection {W : Set (Vec d)} {B V : Vec d → Vec n} {S : Set ℂ}
    (hc : IsPreconnected U) (hf : AnalyticOnNhd ℂ f U) (hn : ∃ x ∈ U, f x ≠ 0)
    (hw : IsOpen W) (hb : AnalyticOnNhd ℂ B W) (hv : AnalyticOnNhd ℂ V W)
    (hS : S ∈ 𝓝 0) (hl : ∀ u ∈ W, ∀ z ∈ S, B u + z • V u ∈ U) :
    IsMeagre (V '' {u ∈ W | ∀ z : S, f (B u + (z : ℂ) • V u) = 0}) := by
  by_contra h
  let G := fun (z : S) u => f (B u + (z : ℂ) • V u)
  have hG (z : S) (u : Vec d) (hu : u ∈ W) : AnalyticAt ℂ (G z) u := by
    have hq : AnalyticAt ℂ (fun w => B w + (z : ℂ) • V w) u :=
      (hb u hu).add ((hv u hu).const_smul (c := (z : ℂ)))
    exact (hf _ (hl u hu z z.property)).comp_of_eq hq rfl
  obtain ⟨y, g, hg, he⟩ := (analytic_zero_sectionCover hw hv hG).exists_section_of_nonmeagre h
  have hy := he.self_of_nhds
  let q := B ∘ g
  have hq : AnalyticAt ℂ q y := (hb _ hy.1.1).comp hg
  obtain ⟨z, hz, hr⟩ := exists_regular_shift (fderiv ℂ q y) hS
  let T := fun v => q v + z • v
  have ht : HasStrictFDerivAt T (fderiv ℂ q y + z • ContinuousLinearMap.id ℂ (Vec n)) y :=
    hq.hasStrictFDerivAt.add (z • ContinuousLinearMap.id ℂ (Vec n)).hasStrictFDerivAt
  have hm : T y ∈ U := by
    simpa only [hy.2] using hl _ hy.1.1 z hz
  have hzero : f =ᶠ[𝓝 (T y)] 0 := by
    rw [← ht.map_nhds_eq_of_surj hr]
    change ∀ᶠ v in 𝓝 y, f (B (g v) + z • v) = 0
    filter_upwards [he] with v hv'
    have h₀ := hv'.1.2 (⟨z, hz⟩ : S)
    change f (B (g v) + z • V (g v)) = 0 at h₀
    rwa [hv'.2] at h₀
  obtain ⟨x, hx, hx'⟩ := hn
  exact hx' (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hm hzero hx)

private def disk (k : ℕ) : Set ℂ := ball 0 (1 / (k + 1 : ℝ))

private theorem exists_disk {L : Vec d × ℂ → Vec n} (hL : Continuous L)
    (ho : IsOpen U) {u : Vec d} (hu : L (u, 0) ∈ U) {P : ℂ → Prop}
    (hp : ∀ᶠ z in 𝓝 0, P z) :
    ∃ k, u ∈ interior {w | ∀ z ∈ disk k, L (w, z) ∈ U} ∧ ∀ z ∈ disk k, P z := by
  have hm : L ⁻¹' U ∈ 𝓝 (u, (0 : ℂ)) := (ho.preimage hL).mem_nhds hu
  obtain ⟨O, hO, T, hT, he⟩ := mem_nhds_prod_iff.mp hm
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hT hp)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have hball : disk k ⊆ ball 0 ε := ball_subset_ball hk.le
  refine ⟨k, mem_interior_iff_mem_nhds.mpr ?_, fun _ hz => (hsub (hball hz)).2⟩
  exact mem_of_superset hO fun w hw z hz => he (show (w, z) ∈ O ×ˢ T from ⟨hw, (hsub (hball hz)).1⟩)

/-- All centers share a single meagre exceptional set of directions. -/
theorem isMeagre_infinite_order_directions (ho : IsOpen U) (hc : IsPreconnected U)
    (hf : AnalyticOnNhd ℂ f U) (hn : ∃ x ∈ U, f x ≠ 0) :
    IsMeagre {v : Vec n | ∃ x ∈ U, analyticOrderAt (fun z : ℂ => f (x + z • v)) 0 = ⊤} := by
  let d := finrank ℂ (Vec n × Vec n)
  let A : Vec d ≃L[ℂ] Vec n × Vec n :=
    (finBasis ℂ (Vec n × Vec n)).equivFun.symm.toContinuousLinearEquiv
  let B := fun u => (A u).1
  let V := fun u => (A u).2
  let W := fun k => interior {u | ∀ z ∈ disk k, B u + z • V u ∈ U}
  let H := fun k => V '' {u ∈ W k | ∀ z : disk k, f (B u + (z : ℂ) • V u) = 0}
  have hH (k : ℕ) : IsMeagre (H k) := by
    apply isMeagre_line_projection hc hf hn isOpen_interior
      (fun u _ => analyticAt_fst.comp (A.toContinuousLinearMap.analyticAt u))
      (fun u _ => analyticAt_snd.comp (A.toContinuousLinearMap.analyticAt u))
      (ball_mem_nhds _ (by positivity))
    exact fun _ hu => interior_subset hu
  apply (isMeagre_iUnion hH).mono
  rintro v ⟨x, hx, hv⟩
  let u := A.symm (x, v)
  have hb : B u = x := congrArg Prod.fst (A.apply_symm_apply (x, v))
  have hv' : V u = v := congrArg Prod.snd (A.apply_symm_apply (x, v))
  let L := fun t : Vec d × ℂ => B t.1 + t.2 • V t.1
  have hL : Continuous L :=
    (A.continuous.fst.comp continuous_fst).add (continuous_snd.smul (A.continuous.snd.comp continuous_fst))
  have h₀ : L (u, 0) = x := by simp only [L, zero_smul, add_zero, hb]
  obtain ⟨k, hu, hk⟩ := exists_disk hL ho (h₀.symm ▸ hx) (analyticOrderAt_eq_top.mp hv)
  refine mem_iUnion.mpr ⟨k, u, ⟨hu, ?_⟩, hv'⟩
  intro z
  rw [hb, hv']
  exact hk z z.property

/-- The direction can be chosen in any prescribed nonempty open set. -/
theorem exists_finite_order_direction (ho : IsOpen U) (hc : IsPreconnected U)
    (hf : AnalyticOnNhd ℂ f U) (hn : ∃ x ∈ U, f x ≠ 0)
    {W : Set (Vec n)} (hw : IsOpen W) (hne : W.Nonempty) :
    ∃ v ∈ W, ∀ x ∈ U, analyticOrderAt (fun z : ℂ => f (x + z • v)) 0 < ⊤ := by
  have hm := isMeagre_infinite_order_directions ho hc hf hn
  obtain ⟨v, hv, hv'⟩ := not_subset.mp (fun h => not_isMeagre_of_isOpen hw hne (hm.mono h))
  exact ⟨v, hv, fun x hx => lt_top_iff_ne_top.mpr fun h => hv' ⟨x, hx, h⟩⟩

end ZilberPink.Coordinates
