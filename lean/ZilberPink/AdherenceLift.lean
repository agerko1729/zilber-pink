import ZilberPink.AdherenceGraph
import ZilberPink.AdherenceTests

/-!
# Lifting a regular patch preserves vanishing at the reference point
-/

namespace ZilberPink.ComplexGerms

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
open Weierstrass
namespace VerticalChart
variable {d : ℕ} {S U : Set (Vec d × ℂ)} {I : Type} [Finite I]

theorem lift (hs : ∀ u ∈ U, ZerosAt S u) (hu : U ∈ 𝓝 (0,0)) (hx : (0,0) ∈ S)
    (hv : Vertical S 0 0)
    (ih : ∀ (T W : Set (Vec d)), ZerosAt T 0 → 0 ∈ T → W ∈ 𝓝 0 → Nonempty (AttachedChart T 0 W)) :
    Nonempty (AttachedChart S (0,0) U) := by
  obtain ⟨J,hJ,a,⟨b⟩⟩ := exists_window hv (hs _ (mem_of_mem_nhds hu)) hu
  letI := hJ
  obtain ⟨L⟩ := ih _ _ a.zeros ⟨0,mem_of_mem_nhds a.near,hx⟩ (b.opened.mem_nhds b.center)
  obtain ⟨R,⟨F⟩⟩ := b.exists_graph L
  let g := fun t => (R.g t,F.f (R.g t))
  let q := fun u : Vec d × ℂ => R.q u.1
  have hr : ∀ᶠ t in 𝓝 0, F.f (R.g t) ∈ a.roots (R.g t) := by
    filter_upwards [R.lands,R.analytic.continuousAt.eventually F.above] with t ht hF
    exact hF ht.1.1
  refine ⟨R.k,g,q,R.analytic.prod (F.analytic.comp R.analytic),
    R.inverse.comp_of_eq analyticAt_fst rfl,?_,?_,?_⟩
  · filter_upwards [R.lands,hr] with t ht hf
    obtain ⟨hz,hw⟩ := (b.roots _ ht.1.2 _).mp hf
    exact ⟨⟨hz,b.lands ⟨ht.1.2,hw⟩⟩,ht.2⟩
  · filter_upwards [F.below,continuousAt_fst.eventually R.covers] with u hF hR hu
    obtain ⟨hp,hz⟩ := hF hu
    exact Prod.ext (hR hp) ((congrArg F.f (hR hp)).trans hz)
  intro T hT hg
  have ht := R.attached _ (b.project hs hT) ((hr.and hg).mono fun t h => ⟨F.f (R.g t),h⟩)
  obtain ⟨z,hz,he⟩ := ht
  simpa only [b.unique z hz] using he

end VerticalChart
end
end ZilberPink.ComplexGerms
