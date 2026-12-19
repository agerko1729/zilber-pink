import ZilberPink.BranchSupports
import ZilberPink.LocalBranchRegular
import ZilberPink.ABULifts

/-! # Comparing all branches over a fiber with compact sets of local lifts -/

namespace ZilberPink.Coordinates.DomainQuotient

open ComplexGerms.LocalBranch Set Filter Function
open scoped Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n d r k l p e : ℕ}
    {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {D : Set (polarizedFrames w a Q)}
    {M : ProjectiveModel X n} {N : ProjectiveModel Y d}
    {u v : DomainQuotient Γ D} {x : X} {y : Y}

namespace BranchMap

variable (P : BranchMap M Γ D p) (S : BranchMap N Γ D p) {Z : Set (DomainQuotient Γ D)}

theorem regular_supports (A : M.LocalPlot univ x e) (hP : range P.map ⊆ Z) (hS : range S.map ⊆ Z)
    (hr : Regular Z (P.val x) p) : P.HasGraph x ∧ ∀ y, P.val x = S.val y → P.Supports S x y := by
  obtain ⟨_,⟨L⟩⟩ := P.charts (P.val x)
  obtain ⟨ψ,q,hψ,hq,h₀,h₁,he⟩ := (L.regular_iff L.mem (hP (mem_range_self _)) p).mp hr
  have hq₀ : q (L.coord (P.val x)) = 0 := h₀ ▸ h₁.self_of_nhds.2
  have hψ' : AnalyticAt ℂ ψ (q (P.coord L x)) := by change AnalyticAt ℂ ψ (q (L.coord (P.val x))); rwa [hq₀]
  have hh : ∀ᶠ v in 𝓝 (P.val x), v ∈ Z → L.coord v = ψ (q (L.coord v)) := by
    filter_upwards [L.isOpen.mem_nhds L.mem,(L.continuous _ L.mem).eventually he] with v hv he hv'
    exact (he ⟨v,⟨hv',hv⟩,rfl⟩).symm
  have hm := (P.near hh).mono fun t ht => ht (hP (mem_range_self _))
  refine ⟨(P.graph_iff L L.mem).mpr ⟨q,ψ,hq,hψ',hm⟩,fun y hy => (P.supports_iff S A hy L L.mem hq hψ' hm).mpr ?_⟩
  rw [congrArg nhds hy] at hh
  exact (S.near hh).mono fun t ht => ht (hS (mem_range_self _))

private theorem near_range {X T : Type} [TopologicalSpace X] [TopologicalSpace T] [T2Space T]
    {f : X → T} (hf : Continuous f) (hk : CompactLifts f)
    {x : T} (hx : x ∈ range f) {Q : T → Prop} (hh : ∀ y, f y = x → ∀ᶠ z in 𝓝 y, Q (f z)) :
    ∀ᶠ t in 𝓝 x, t ∈ range f → Q t := by
  obtain ⟨K,hK,h⟩ := hk x (subset_closure hx)
  let U := interior {y | Q (f y)}
  have hc : IsClosed (f '' (K \ U)) := ((hK.diff isOpen_interior).image hf).isClosed
  have hx' : x ∉ f '' (K \ U) := fun ⟨y,hy,he⟩ => hy.2 (mem_interior_iff_mem_nhds.mpr (hh y he))
  filter_upwards [hc.isOpen_compl.mem_nhds hx',h] with t ht h h'
  obtain ⟨y,hy,rfl⟩ := h h'
  exact interior_subset (s := {y | Q (f y)}) (Classical.byContradiction fun hn => ht ⟨y,⟨hy,hn⟩,rfl⟩ : y ∈ U)

theorem regular_of_supports [T2Space (DomainQuotient Γ D)] (A : M.LocalPlot univ x e) (L : EmbeddingChart (P.val x) k)
    (hP : range P.map ⊆ range S.map) (hS : CompactLifts S.map)
    (hz : ComplexGerms.ZerosAt (L.coord '' (range S.map ∩ L.region)) (P.coord L x))
    (hg : P.HasGraph x) (ha : ∀ y, P.val x = S.val y → P.Supports S x y) :
    Regular (range S.map) (P.val x) p := by
  let Z := L.coord '' (range S.map ∩ L.region)
  obtain ⟨q,ψ,hq,hψ,he⟩ := hg L L.mem
  have hh : ∀ᶠ v in 𝓝 (P.val x), v ∈ range S.map → L.coord v = ψ (q (L.coord v)) := by
    apply near_range S.continuous hS (hP (mem_range_self _))
    intro y hy
    exact (N.eventually_point_iff (N.value y) _).mpr
      ((P.supports_iff S A hy.symm L L.mem hq hψ he).mp (ha _ hy.symm))
  have hx := hP (mem_range_self (M.point x))
  have hu : ∀ᶠ t in 𝓝 (P.coord L x), t ∈ Z → t = ψ (q t) := by
    have h := L.continuous_recover.mono (image_mono inter_subset_right) (L.coord (P.val x))
      (show L.coord (P.val x) ∈ Z from ⟨_,⟨hx,L.mem⟩,rfl⟩)
    have ht : Tendsto L.recover (𝓝[Z] (P.coord L x)) (𝓝 (P.val x)) := by
      simpa only [L.left_inv _ L.mem] using h.tendsto
    apply eventually_nhdsWithin_iff.mp
    filter_upwards [ht.eventually hh,self_mem_nhdsWithin] with t h ht
    obtain ⟨hm,he⟩ := L.recover_spec ht
    simpa only [he] using h hm
  apply (L.regular_iff L.mem hx p).mpr
  let f := P.coord L ∘ A.g
  have h₀ : f 0 = P.coord L x := congrArg (P.coord L) A.center
  have ht : M.Near x (fun y => P.coord L y ∈ Z) := (P.near (L.isOpen.mem_nhds L.mem)).mono
    fun y hy => ⟨_,⟨hP (mem_range_self _),hy⟩,rfl⟩
  have hf : Full p f 0 := P.full L L.mem A
  rw [← h₀] at hq hψ hz hu
  change ComplexGerms.RegularAt Z (P.coord L x) p
  rw [← h₀]
  exact hf.regular ((show M.GermAnalytic (P.coord L) (A.g 0) by rw [A.center]; exact P.germ L L.mem).plot A.plot) hq hψ hz
    (A.plot.eventually_of_near (show M.Near (A.g 0) _ by rw [A.center]; exact ht)) hu

end BranchMap
end ZilberPink.Coordinates.DomainQuotient
