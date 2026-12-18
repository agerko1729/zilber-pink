import ZilberPink.RegularGerm

/-!
# Changing the parameter of a local quotient

Two maps on a germ have the same fibers. One parameterizes
a subset in a target space. The other maps neighborhoods to
neighborhoods of its central value. This yields mutually inverse
germs, one of which is continuous at the center.
-/

namespace ZilberPink.ComplexGerms

open Set Filter
open scoped Topology

private theorem factor_on {E F Y : Type*} (φ : E → Y) (a : E → F) (c : F) {W : Set E}
    (h : ∀ u ∈ W, ∀ v ∈ W, φ u = φ v → a u = a v) :
    ∃ f : Y → F, ∀ u ∈ W, f (φ u) = a u := by
  classical
  let f (y : Y) := if h : y ∈ φ '' W then a h.choose else c
  refine ⟨f, fun u hu => ?_⟩
  have he : φ u ∈ φ '' W := ⟨u, hu, rfl⟩
  exact (dif_pos he).trans (h _ he.choose_spec.1 u hu he.choose_spec.2)

theorem exists_quotient_parameter {E F Y : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [TopologicalSpace Y] {φ : E → Y} {a : E → F} {s : E} {t : F} {x : Y} {A : Set Y}
    (hφ : φ s = x) (ha : a s = t) (hc : ContinuousAt φ s) (hm : map a (𝓝 s) = 𝓝 t)
    (hs : ∀ᶠ u in 𝓝 s, φ u ∈ A)
    (hcov : ∀ U ∈ 𝓝 s, ∀ᶠ y in 𝓝 x, y ∈ A → ∃ u ∈ U, φ u = y)
    (heq : ∀ᶠ u in 𝓝 (s, s), φ u.1 = φ u.2 ↔ a u.1 = a u.2) :
    ∃ (f : Y → F) (g : F → Y), f x = t ∧ g t = x ∧ ContinuousAt g t ∧
      (f ∘ φ =ᶠ[𝓝 s] a) ∧ (g ∘ a =ᶠ[𝓝 s] φ) ∧
      (∀ᶠ u in 𝓝 t, g u ∈ A ∧ f (g u) = u) ∧ (∀ᶠ y in 𝓝 x, y ∈ A → g (f y) = y) := by
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp heq
  let W := U ∩ V
  have hW : W ∈ 𝓝 s := inter_mem hU hV
  have hi (u : E) (hu : u ∈ W) (v : E) (hv : v ∈ W) : φ u = φ v ↔ a u = a v :=
    hUV (show (u, v) ∈ U ×ˢ V from ⟨hu.1, hv.2⟩)
  obtain ⟨f, hf⟩ := factor_on φ a t (fun u hu v hv => (hi u hu v hv).mp)
  obtain ⟨g, hg⟩ := factor_on a φ x (fun u hu v hv => (hi u hu v hv).mpr)
  have hf' : f ∘ φ =ᶠ[𝓝 s] a := mem_of_superset hW hf
  have hg' : g ∘ a =ᶠ[𝓝 s] φ := mem_of_superset hW hg
  have hfx : f x = t := by rw [← hφ, hf _ (mem_of_mem_nhds hW), ha]
  have hgt : g t = x := by rw [← ha, hg _ (mem_of_mem_nhds hW), hφ]
  refine ⟨f, g, hfx, hgt, ?_, hf', hg', ?_, ?_⟩
  · change map g (𝓝 t) ≤ 𝓝 (g t)
    rw [hgt, ← hφ, ← hm, map_map, map_congr hg']
    exact hc
  · rw [← hm, eventually_map]
    filter_upwards [hW, hs] with u hu hv
    rw [hg u hu, hf u hu]
    exact ⟨hv, rfl⟩
  · filter_upwards [hcov W hW] with y hy h
    obtain ⟨u, hu, rfl⟩ := hy h
    rw [hf u hu, hg u hu]

end ZilberPink.ComplexGerms