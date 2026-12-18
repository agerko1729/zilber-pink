import ZilberPink.ArcParameter

/-!
# Regularity off the center of a finite union of arc germs

Over a common power of the parameter there are only finitely
many choices of arc and root of unity. Each pair of analytic
branches either agrees locally or separates on the punctured
disk. Inverting the power there gives a local parametrization
of the entire subset.
-/

namespace ZilberPink.ComplexGerms

open Coordinates Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Set E} {x : E}

private theorem scalar_chart {f : ℂ → E} {q : E → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hq : AnalyticAt ℂ q (f z))
    (hl : ∀ᶠ t in 𝓝 z, f t ∈ S ∧ q (f t) = t)
    (hr : ∀ᶠ u in 𝓝 (f z), u ∈ S → f (q u) = u) : RegularAt S (f z) 1 := by
  let a := fun t : Vec 1 => t 0 + z
  let b := fun y (_ : Fin 1) => q y - z
  let P : Vec 1 →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  have ha : AnalyticAt ℂ a 0 := (P.analyticAt 0).add analyticAt_const
  have ha₀ : a 0 = z := zero_add _
  have hb : AnalyticAt ℂ b (f z) := analyticAt_pi_iff.mpr fun _ => hq.sub analyticAt_const
  have ht : Tendsto a (𝓝 0) (𝓝 z) := by simpa only [ha₀] using ha.continuousAt.tendsto
  refine ⟨f ∘ a, b, hf.comp_of_eq ha ha₀, hb, congrArg f ha₀, ?_, ?_⟩
  · filter_upwards [ht.eventually hl] with t h
    refine ⟨h.1, funext fun i => ?_⟩
    change q (f (a t)) - z = t i
    rw [h.2, show a t = t 0 + z from rfl, add_sub_cancel_right, Subsingleton.elim (0 : Fin 1) i]
  · filter_upwards [hr] with y hy hS
    exact (congrArg f (sub_add_cancel (q y) z)).trans (hy hS)

private theorem branch_eq {f g : ℂ → E} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    ∀ᶠ t in 𝓝 (0 : ℂ), t ≠ 0 → f t = g t → f =ᶠ[𝓝 t] g := by
  rcases hf.eventually_eq_or_eventually_ne hg with h | h
  · filter_upwards [eventually_eventually_nhds.mpr h] with t ht _ _
    exact ht
  · filter_upwards [eventually_nhdsWithin_iff.mp h] with t ht hn he
    exact (ht hn he).elim

variable {ι : Type*} [Finite ι] {c : ι → ℂ → E}

private theorem of_common_coordinate [CompleteSpace E]
    (ha : ∀ i, AnalyticAt ℂ (c i) 0) (h₀ : ∀ i, c i 0 = x)
    (he : 𝓝[S] x = ⨆ i, map (c i) (𝓝 0)) {N : ℕ} (hn : 0 < N) {p : E → ℂ}
    (hp : ∀ y, AnalyticAt ℂ p y) (hc : ∀ i, ∀ᶠ t in 𝓝 0, c i t = x ∨ p (c i t) = t ^ N) :
    ∀ᶠ y in 𝓝 x, y ∈ S → y ≠ x → RegularAt S y 1 := by
  classical
  have hcov : ∀ᶠ y in 𝓝 x, y ∈ S → y ≠ x → ∃ j t, c j t = y ∧ p y = t ^ N := by
    apply eventually_nhdsWithin_iff.mp
    rw [he, eventually_iSup]
    intro i
    exact (hc i).mono fun t ht hne => ⟨i, t, rfl, ht.resolve_left hne⟩
  apply eventually_nhdsWithin_iff.mp
  rw [he, eventually_iSup]
  intro i
  change ∀ᶠ z in 𝓝 0, c i z ≠ x → RegularAt S (c i z) 1
  have ht : Tendsto (c i) (𝓝 0) (𝓝[S] x) := he.symm ▸ le_iSup (fun i => map (c i) (𝓝 0)) i
  let K := ↥(Polynomial.nthRootsFinset N (1 : ℂ))
  let b := fun j (ξ : K) (u : ℂ) => c j (ξ.val * u)
  have hb (j) (ξ : K) : AnalyticAt ℂ (b j ξ) 0 :=
    (ha j).comp_of_eq (analyticAt_const.mul analyticAt_id) (mul_zero _)
  have hh := eventually_all.mpr fun j => eventually_all.mpr fun ξ : K =>
    (hb j ξ).eventually_analyticAt.and (branch_eq (hb j ξ) (ha i))
  filter_upwards [(ha i).eventually_analyticAt, hh,
    eventually_eventually_nhds.mpr ((ht.eventually self_mem_nhdsWithin).and (hc i)),
    (ht.mono_right nhdsWithin_le_nhds).eventually (eventually_eventually_nhds.mpr hcov)]
    with z ha hh hl hcov hz
  have hz₀ : z ≠ 0 := fun h => hz (by rw [h, h₀])
  have heq : p (c i z) = z ^ N := hl.self_of_nhds.2.resolve_left hz
  obtain ⟨q, hq, hq₀, hql, hqr⟩ := Arc.power_inverse hn hz₀
  let g := q ∘ p
  have hg : AnalyticAt ℂ g (c i z) := hq.comp_of_eq (hp _) heq
  have hg₀ : g (c i z) = z := (congrArg q heq).trans hq₀
  have hgt : Tendsto g (𝓝 (c i z)) (𝓝 z) := by simpa only [hg₀] using hg.continuousAt.tendsto
  refine scalar_chart ha hg ?_ ?_
  · filter_upwards [hl, ha.continuousAt.eventually_ne hz, hql] with t h ht hq
    exact ⟨h.1, (congrArg q (h.2.resolve_left ht)).trans hq⟩
  · have hpt : Tendsto p (𝓝 (c i z)) (𝓝 (z ^ N)) := by rw [← heq]; exact (hp _).continuousAt
    have hcase (j) (ξ : K) : ∀ᶠ y in 𝓝 (c i z), b j ξ (g y) = y → c i (g y) = y := by
      by_cases he : b j ξ z = c i z
      · filter_upwards [hgt.eventually ((hh j ξ).2 hz₀ he)] with y h he
        exact h.symm.trans he
      · have hd : ContinuousAt (fun y => b j ξ (g y) - y) (c i z) :=
          (((hh j ξ).1.comp_of_eq hg hg₀).sub analyticAt_id).continuousAt
        have hne : b j ξ (g (c i z)) - c i z ≠ 0 := by rw [hg₀]; exact sub_ne_zero.mpr he
        filter_upwards [hd.eventually_ne hne] with y h he
        exact (h (sub_eq_zero.mpr he)).elim
    filter_upwards [hcov, eventually_ne_nhds hz, hgt.eventually (eventually_ne_nhds hz₀),
      hpt.eventually hqr, eventually_all.mpr fun j => eventually_all.mpr (hcase j)]
      with y hcov hy hg hq hcase hS
    obtain ⟨j, t, ht, hp⟩ := hcov hS hy
    have he : g y ^ N = t ^ N := hq.trans hp
    let ξ : K := ⟨t / g y, (Polynomial.mem_nthRootsFinset hn _).mpr (by
      rw [div_pow, ← he, div_self (pow_ne_zero _ hg)])⟩
    exact hcase j ξ ((congrArg (c j) (div_mul_cancel₀ t hg)).trans ht)

/-- If the subset germ is a finite union of holomorphic arc
image germs, every other sufficiently close point on it is
regular of dimension one. Constant arcs are allowed. -/
theorem regularAt_of_arcs [FiniteDimensional ℂ E]
    (ha : ∀ i, AnalyticAt ℂ (c i) 0) (h₀ : ∀ i, c i 0 = x)
    (he : 𝓝[S] x = ⨆ i, map (c i) (𝓝 0)) :
    ∀ᶠ y in 𝓝 x, y ∈ S → y ≠ x → RegularAt S y 1 := by
  letI := FiniteDimensional.complete ℂ E
  obtain ⟨L, N, f, hn, hf⟩ := Arc.common_coordinate ha h₀
  have he' : 𝓝[S] x = ⨆ i, map (f i) (𝓝 0) := he.trans (iSup_congr fun i => (hf i).2.2.1.symm)
  exact of_common_coordinate (fun i => (hf i).1) (fun i => (hf i).2.1) he' hn
    (p := fun y => L (y - x)) (fun y => (L.analyticAt _).comp (analyticAt_id.sub analyticAt_const))
    (fun i => (hf i).2.2.2)

end ZilberPink.ComplexGerms
