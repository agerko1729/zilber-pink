import ZilberPink.LocalBranchUnique
import ZilberPink.ComplexGerms

/-! # A graph containing the entire analytic image gives regularity -/

namespace ZilberPink.ComplexGerms.LocalBranch

open Coordinates Function Filter Set
open scoped Topology
variable {d k n : ℕ} {x : Vec d} {f : Vec d → Vec n} {q : Vec n → Vec k} {ψ : Vec k → Vec n}
    {S : Set (Vec n)}

theorem Full.regular (hd : Full k f x) (hf : AnalyticAt ℂ f x) (hq : AnalyticAt ℂ q (f x))
    (hψ : AnalyticAt ℂ ψ (q (f x))) (hs : ZerosAt S (f x)) (hl : ∀ᶠ t in 𝓝 x, f t ∈ S)
    (he : ∀ᶠ t in 𝓝 (f x), t ∈ S → t = ψ (q t)) : RegularAt S (f x) k := by
  have hg : f =ᶠ[𝓝 x] ψ ∘ (q ∘ f) := (hl.and (hf.continuousAt.eventually he)).mono fun _ h => h.2 h.1
  have hc : ψ (q (f x)) = f x := hg.self_of_nhds.symm
  have hin : q ∘ ψ =ᶠ[𝓝 (q (f x))] id := by
    apply unique_of_dense (hq.comp hf) (hd.dense hf hq hψ hg) (hq.comp_of_eq hψ hc) analyticAt_id
    exact hg.mono fun _ h => congrArg q h.symm
  obtain ⟨F,ha,ht⟩ := hs
  have hu (g) (hgm : g ∈ F) : ∀ᶠ t in 𝓝 (q (f x)), g (ψ t) = 0 := by
    apply hd.identifies hf hq hψ hg (ha g hgm) (analyticAt_const (v := (0:ℂ)))
    filter_upwards [hl,hf.continuousAt.eventually ht] with y hy hy'
    exact (hy'.mp hy) g hgm
  have hland : ∀ᶠ t in 𝓝 (q (f x)), ψ t ∈ S := by
    have hcont : Tendsto ψ (𝓝 (q (f x))) (𝓝 (f x)) := by simpa only [hc] using hψ.continuousAt.tendsto
    filter_upwards [hcont.eventually ht,(eventually_all_finset F).mpr hu] with t h h'
    exact h.mpr h'
  let a := fun t => t + q (f x)
  have ha : AnalyticAt ℂ a 0 := analyticAt_id.add analyticAt_const
  have ha₀ : a 0 = q (f x) := zero_add _
  have hcont : Tendsto a (𝓝 0) (𝓝 (q (f x))) := ha₀ ▸ ha.continuousAt
  refine ⟨ψ ∘ a,fun t => q t - q (f x),hψ.comp_of_eq ha ha₀,hq.sub analyticAt_const,
    by simp [ha₀,hc],?_,?_⟩
  · filter_upwards [hcont.eventually hland,hcont.eventually hin] with t hm hi
    refine ⟨hm,?_⟩
    change q (ψ (a t)) = a t at hi
    change q (ψ (a t)) - q (f x) = t
    rw [hi,show a t = t+q (f x) from rfl,add_sub_cancel_right]
  filter_upwards [he] with y hy hS
  simpa only [Function.comp_apply,a,sub_add_cancel] using (hy hS).symm

end ZilberPink.ComplexGerms.LocalBranch
