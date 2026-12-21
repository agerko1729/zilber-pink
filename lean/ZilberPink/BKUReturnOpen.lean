import ZilberPink.RegularGerm

/-!
# Open images in a regular curve germ

A varying analytic plot fills the germ even where
its derivative vanishes. The argument uses a local
scalar coordinate and the holomorphic open mapping theorem.
-/

namespace ZilberPink.ComplexGerms.RegularAt

open Coordinates Filter Set
open scoped Topology

theorem one_fills {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {d : ℕ} {S : Set E} {x : E} (h : RegularAt S x 1) {f : Vec d → E}
    (hf : AnalyticAt ℂ f 0) (h₀ : f 0 = x) (hs : ∀ᶠ t in 𝓝 0, f t ∈ S)
    (hn : ∃ᶠ t in 𝓝 0, f t ≠ x) : map f (𝓝 0) = 𝓝[S] x := by
  subst x
  have ht : map f (𝓝 0) ≤ 𝓝[S] (f 0) := tendsto_nhdsWithin_iff.mpr ⟨hf.continuousAt,hs⟩
  obtain ⟨ψ,q,_,hq,_,_,he⟩ := h
  let v := fun y => q y 0
  let u := fun z : ℂ => ψ (fun _ => z)
  have hv : AnalyticAt ℂ v (f 0) := analyticAt_pi_iff.mp hq 0
  have hu : ∀ᶠ y in 𝓝[S] (f 0), u (v y) = y := by
    filter_upwards [eventually_nhdsWithin_iff.mpr he] with y hy
    change ψ (fun _ => q y 0) = y
    rw [show (fun _ => q y 0) = q y from funext fun i => congrArg (q y) (Subsingleton.elim _ _),hy]
  have hr : ∀ᶠ t in 𝓝 0, u (v (f t)) = f t := ht hu
  have ho : 𝓝 (v (f 0)) ≤ map (v ∘ f) (𝓝 0) := by
    rcases (hv.comp hf).eventually_constant_or_nhds_le_map_nhds with hh | hh
    · obtain ⟨t,hn',hr',hh'⟩ := (hn.and_eventually (hr.and hh)).exists
      exact (hn' (hr'.symm.trans ((congrArg u hh').trans hr.self_of_nhds))).elim
    exact hh
  refine le_antisymm ht (fun B hB => ?_)
  have hh : ∀ᶠ t in 𝓝 (v (f 0)), u t ∈ B := by
    apply ho
    change ∀ᶠ s in 𝓝 0, u (v (f s)) ∈ B
    filter_upwards [hr,show ∀ᶠ s in 𝓝 0, f s ∈ B from hB] with s he' h'
    rwa [he']
  exact (hu.and ((hv.continuousAt.eventually hh).filter_mono nhdsWithin_le_nhds)).mono fun _ h' =>
    h'.1 ▸ h'.2

end ZilberPink.ComplexGerms.RegularAt
