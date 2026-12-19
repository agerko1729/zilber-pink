import ZilberPink.RelativeLawsUniform

/-!
# Recovering both tests and the second moment along a dense isometry
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace RelativeLaws
variable {X : Type*} [PseudoMetricSpace X] (P : RelativeLaws X)

variable {Y : Type*} [PseudoMetricSpace Y] {f : X → Y} (hf : Isometry f) (hd : DenseRange f)

include hf hd in
theorem along {I : Type*} {l : Ultrafilter I} {a b : I → X} {x y : Y}
    (ha : Tendsto (fun i => f (a i)) l (𝓝 x)) (hb : Tendsto (fun i => f (b i)) l (𝓝 y)) :
    ∃ Q : Law, Q.second = dist x y ^ 2 ∧
      ∀ u s, Tendsto (fun i => (P.law (a i) (b i)).test u s) l (𝓝 (Q.test u s)) := by
  have he : Tendsto (fun i => (P.law (a i) (b i)).second) l (𝓝 (dist x y ^ 2)) := by
    simpa only [P.second,hf.dist_eq] using (ha.dist hb).pow 2
  refine Law.no_loss he (P.uniform ?_)
  intro ε hε
  have h (x : Y) (u : I → X) (hu : Tendsto (fun i => f (u i)) l (𝓝 x)) :
      ∃ c, ∀ᶠ i in (l:Filter I), dist (u i) c ^ 2 < ε := by
    obtain ⟨c,hc⟩ := hd.exists_dist_lt x (Real.sqrt_pos.mpr hε)
    have he' : dist x (f c)^2 < ε := by
      nlinarith only [hc,Real.sq_sqrt hε.le,dist_nonneg (x := x) (y := f c)]
    have hlim : Tendsto (fun i => dist (u i) c ^ 2) l (𝓝 (dist x (f c)^2)) := by
      simpa only [hf.dist_eq] using (hu.dist (tendsto_const_nhds (x := f c))).pow 2
    exact ⟨c,hlim.eventually (gt_mem_nhds he')⟩
  obtain ⟨c,hc⟩ := h x a ha
  obtain ⟨d,hd'⟩ := h y b hb
  exact ⟨c,d,hc.and hd'⟩

end RelativeLaws

end
end ZilberPink.Transport
