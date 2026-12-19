import ZilberPink.AdherenceBranches

/-!
# A single graph describes the full germ above a generic parameter
-/

namespace ZilberPink.ComplexGerms

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
open Weierstrass
namespace VerticalChart
variable {d : ℕ} {S U : Set (Vec d × ℂ)} {I : Type} [Finite I]

variable {a : Patch S I} (b : Window a U)

structure Graph (y : Vec d) where
  f : Vec d → ℂ
  analytic : AnalyticAt ℂ f y
  above : ∀ᶠ t in 𝓝 y, t ∈ a.projection → f t ∈ a.roots t
  below : ∀ᶠ u in 𝓝 (y, f y), u ∈ S → u.1 ∈ a.projection ∧ f u.1 = u.2

theorem Window.exists_graph (L : AttachedChart a.projection 0 b.W) :
    ∃ R : AttachedChart a.projection 0 b.W, Nonempty (Graph (a := a) (R.g 0)) := by
  classical
  have H := L.analytic.continuousAt.eventually (L.inverse.eventually_analyticAt.and L.covers.eventually_nhds)
  obtain ⟨t,⟨J,hJ,f,hf,hi,he⟩,⟨⟨hy,hw⟩,hq⟩,⟨R,hR⟩,ha,hc⟩ :=
    ((b.branches L).and ((L.lands.and (L.nearby.and H)).filter_mono generic_le_nhds)).exists
  letI := hJ
  let y := L.g t
  obtain ⟨z,hz,hys⟩ := hy
  have hz' := (b.roots y hw z).mpr ⟨hys,hz⟩
  obtain ⟨i,hei⟩ := (he.self_of_nhds z).mp hz'
  let F := fun j => f j ∘ L.q
  have hF (j) : AnalyticAt ℂ (F j) y := (hf j).comp_of_eq ha hq
  have h0 (j) : F j y = f j t := congrArg (f j) hq
  have eqz : F i y = z := (h0 i).trans hei
  have hm : ∀ᶠ u in 𝓝 y, u ∈ a.projection → ∀ w, w ∈ a.roots u ↔ ∃ j, F j u = w := by
    have ht : Tendsto L.q (𝓝 y) (𝓝 t) := hq ▸ ha.continuousAt.tendsto
    filter_upwards [ht.eventually he,hc] with u hu hu' hp w
    simpa only [hu' hp,F,comp_apply] using hu w
  have sep : ∀ᶠ u in 𝓝 (y,z), ∀ j, F j u.1 = u.2 → j = i := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j = i
    · exact .of_forall (fun _ _ => hj)
    have hn : F j y ≠ z := fun he => hj (hi ((h0 j).symm.trans (he.trans hei.symm)))
    have ht : ContinuousAt (fun u : Vec d × ℂ => F j u.1 - u.2) (y,z) :=
      ((hF j).continuousAt.comp_of_eq continuousAt_fst rfl).sub continuousAt_snd
    exact (ht.eventually_ne (sub_ne_zero.mpr hn)).mono fun _ h he => (h (sub_eq_zero.mpr he)).elim
  refine ⟨R,?_⟩
  rw [hR]
  refine ⟨F i,hF i,hm.mono (fun u hu hp => (hu hp _).mpr ⟨i,rfl⟩),?_⟩
  change ∀ᶠ u in 𝓝 (y,F i y), _
  rw [eqz]
  filter_upwards [sep,continuousAt_fst.eventually hm,prod_mem_nhds (b.opened.mem_nhds hw)
    (mem_interior_iff_mem_nhds.mp (b.inside (b.small _ hw _ hz')))] with u hu hu' hv hS
  have hp : u.1 ∈ a.projection := ⟨u.2,hv.2,hS⟩
  obtain ⟨j,hj⟩ := (hu' hp _).mp ((b.roots _ hv.1 _).mpr ⟨hS,hv.2⟩)
  exact ⟨hp,hu j hj ▸ hj⟩

end VerticalChart
end
end ZilberPink.ComplexGerms
