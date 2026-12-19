import ZilberPink.AAKVelocity
import ZilberPink.UFFiberDimension
import ZilberPink.SPProductPlot

/-!
# Lower bounds using isolated analytic cuts in a product

The bases need not be smooth or irreducible.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter Module
open scoped Topology

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m k l : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} {f : X → T} {x : X}

theorem RegularInCharts.pull_germAnalytic (hf : M.RegularInCharts N f) {F : T → Vec k}
    (hF : N.GermAnalytic F (f x)) : M.GermAnalytic (F ∘ f) x := by
  obtain ⟨i,j,L,hi,hL,hn⟩ := hf.holomorphicInCharts x
  obtain ⟨G,hG,he⟩ := hF.in_chart hn.self.1
  refine ⟨i,hi,G ∘ L,hG.comp_of_eq hL hn.self.2.symm,?_⟩
  exact (hn.and (hf.preimage_near he)).mono fun _ h => h.2.trans (congrArg G h.1.2)

theorem GermAnalytic.sub_vec {F G : X → Vec k} (hf : M.GermAnalytic F x)
    (hg : M.GermAnalytic G x) : M.GermAnalytic (fun y => F y - G y) x := by
  obtain ⟨i,hi,P,hP,he⟩ := hf
  obtain ⟨Q,hQ,he'⟩ := hg.in_chart hi
  refine ⟨i,hi,fun u => P u - Q u,hP.sub hQ,?_⟩
  exact (he.and he').mono fun _ h => congrArg₂ (· - ·) h.1 h.2

theorem sdim_le_of_isolated_cut {Y : Subvariety X} (hx : x ∈ (Y : Set X))
    {F : X → Vec k} {Q : X → Vec l} (hF : M.GermAnalytic F x) (hQ : M.GermAnalytic Q x)
    (hi : M.Near x (fun y => y ∈ (Y : Set X) → F y = F x → Q y = Q x → y = x)) :
    sdim Y ≤ (k : ℤ) + l := by
  obtain ⟨y,C,_,hr⟩ := exists_full_rank_on hx hF hQ hi hi
  have hk := (fderiv ℂ (F ∘ C.g) 0).toLinearMap.range.finrank_le
  rw [finrank_pi,Fintype.card_fin] at hk
  unfold sdim
  omega

private theorem exists_plot_full (M : ProjectiveModel X n) (Y : Subvariety X) :
    ∃ x, Nonempty (M.ImmersedPlot Y x (Order.height Y).toNat) := by
  obtain ⟨_,_,hn,he⟩ := M.generic_immersedPlot_on Y
  obtain ⟨x,hx,h⟩ := not_subset.mp hn
  exact ⟨x,he x hx h⟩

theorem add_sdim_le_product (M : ProjectiveModel X n) (N : ProjectiveModel T m)
    (Y : Subvariety X) (B : Subvariety T) :
    sdim Y + sdim B ≤ sdim (M.productVariety N Y B) := by
  obtain ⟨_,⟨A⟩⟩ := M.exists_plot_full Y
  obtain ⟨_,⟨D⟩⟩ := N.exists_plot_full B
  obtain ⟨C⟩ := A.exists_product D
  have hr := (M.segre N).plot_rank_le_sdim (M.productVariety N Y B) C.plot C.chart.self_of_nhds C.lands
  have hi : Function.Injective (fderiv ℂ ((M.segre N).chart C.j ∘ C.g) 0).toLinearMap := C.immersed
  rw [LinearMap.finrank_range_of_inj hi, finrank_pi, Fintype.card_fin, Nat.cast_add] at hr
  exact hr

end ZilberPink.Coordinates.ProjectiveModel
