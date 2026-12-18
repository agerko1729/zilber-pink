import ZilberPink.FiberCover
import ZilberPink.PatchProjection

/-!
# Holomorphic equations for finite projections

Local boundedness and a nontrivial vertical equation at each
center suffice. The analogous constructibility theorem allows
inequations, and the fiber product is generically holomorphic.
-/

namespace ZilberPink.Coordinates.Weierstrass

open ComplexGerms Set Filter
open scoped Topology

variable {d : ℕ} {S : Set (Vec d × ℂ)} {x : Vec d}

private theorem projection_cover (hb : BoundedNear S x) (hv : ∀ w, Vertical S x w)
    {I : ℂ → Type} {Q : (w : ℂ) → Set (I w) → Prop}
    (a : ∀ w, FiberPatch S x w (I w) (Q w)) :
    ∃ F : Finset ℂ, ∀ᶠ y in 𝓝 x, y ∈ (⋃ w ∈ F, (a w).projection) ↔ ∃ w, (y, w) ∈ S := by
  obtain ⟨F, hF⟩ := hb.finite_centers hv
  refine ⟨F, ?_⟩
  filter_upwards [hF (fun w => (a w).U) (fun w _ => (a w).near)] with y hy
  constructor
  · intro h
    obtain ⟨_, _, z, _, hz⟩ := mem_iUnion₂.mp h
    exact ⟨z, hz⟩
  · rintro ⟨z, hz⟩
    obtain ⟨w, hw, hu⟩ := hy z hz
    exact mem_iUnion₂.mpr ⟨w, hw, z, hu, hz⟩

theorem image_zeros (hb : BoundedNear S x) (hv : ∀ w, Vertical S x w)
    (hc : ∀ w, ZerosAt S (x, w)) : ZerosAt {y | ∃ w, (y, w) ∈ S} x := by
  choose I hI a _ using fun w => (hv w).zero_patch (hc w) univ_mem
  obtain ⟨F, he⟩ := projection_cover hb hv a
  exact (ZerosAt.biUnion F _ (fun w _ => (a w).zeros)).congr he

theorem image_constructible (hb : BoundedNear S x) (hv : ∀ w, Vertical S x w)
    (hc : ∀ w, ConstructibleAt S (x, w)) : ConstructibleAt {y | ∃ w, (y, w) ∈ S} x := by
  choose I hI Q a _ using fun w => (hv w).constructible_patch (hc w) univ_mem
  obtain ⟨F, he⟩ := projection_cover hb hv a
  exact (ConstructibleAt.biUnion F _ (fun w _ => (a w).constructible)).congr he

private theorem local_fiber_list (hb : BoundedNear S x) (hv : ∀ w, Vertical S x w)
    (hc : ∀ w, ConstructibleAt S (x, w)) :
    ∃ (L : Vec d → Finset ℂ) (n : ℕ),
      (∀ᶠ y in 𝓝 x, ∀ z, z ∈ L y ↔ (y, z) ∈ S) ∧ (∀ y, (L y).card ≤ n) ∧
      (∀ᶠ y in generic x, ∀ w : ℂ,
        AnalyticAt ℂ (fun v : Vec d × ℂ => ∏ z ∈ L v.1, (v.2 - z)) (y, w)) := by
  classical
  obtain ⟨F, hF⟩ := hb.finite_centers hv
  obtain ⟨U, hU, hsep⟩ := separated_centers F
  choose I hI Q a ha using fun w => (hv w).constructible_patch (hc w) (hU w)
  let L := fun y => F.biUnion (fun w => (a w).roots y)
  have hm := hF (fun w => (a w).U) (fun w _ => (a w).near)
  have he := (eventually_all_finset F).mpr (fun w _ => (a w).mem_roots)
  have hp : ∀ᶠ y in 𝓝 x, (F : Set ℂ).PairwiseDisjoint (fun w => (a w).roots y) := by
    filter_upwards [he] with y hy w hw u hu hn
    exact Finset.disjoint_left.mpr fun z hz hz' => Set.disjoint_left.mp (hsep hw hu hn)
      (ha w ((hy w hw z).mp hz).2) (ha u ((hy u hu z).mp hz').2)
  refine ⟨L, ∑ w ∈ F, (a w).m, ?_, ?_, ?_⟩
  · filter_upwards [hm, he] with y hm he z
    constructor
    · intro h
      obtain ⟨w, hw, hz⟩ := Finset.mem_biUnion.mp h
      exact ((he w hw z).mp hz).1
    · intro h
      obtain ⟨w, hw, hz⟩ := hm z h
      exact Finset.mem_biUnion.mpr ⟨w, hw, (he w hw z).mpr ⟨h, hz⟩⟩
  · intro y
    exact Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun w _ => (a w).card_roots y))
  · have hg := (eventually_all_finset F).mpr (fun w _ => (a w).generic_analytic)
    filter_upwards [hg, (eventually_eventually_nhds.mpr hp).filter_mono generic_le_nhds] with y hy hp w
    refine (Finset.analyticAt_fun_prod F (fun u hu => hy u hu w)).congr ?_
    filter_upwards [continuous_fst.continuousAt.eventually hp] with v hv
    exact (Finset.prod_biUnion hv).symm

/-- No condition is imposed over the vertex. The bound on the
number of distinct roots is initially only local. -/
theorem exists_fiber_list (hb : ∀ x ≠ 0, BoundedNear S x)
    (hv : ∀ x ≠ 0, ∀ w, Vertical S x w)
    (hc : ∀ x ≠ 0, ∀ w, ConstructibleAt S (x, w)) :
    ∃ L : Vec d → Finset ℂ, (∀ x ≠ 0, ∀ w, w ∈ L x ↔ (x, w) ∈ S) ∧
      (∀ x ≠ 0, ∃ n, ∀ᶠ y in 𝓝 x, (L y).card ≤ n) ∧
      (∀ x ≠ 0, ∀ᶠ y in generic x, ∀ w : ℂ,
        AnalyticAt ℂ (fun v : Vec d × ℂ => ∏ z ∈ L v.1, (v.2 - z)) (y, w)) := by
  classical
  choose T n he hn ha using fun x hx => local_fiber_list (hb x hx) (hv x hx) (hc x hx)
  let L := fun x => if h : x ≠ 0 then T x h x else ∅
  have hm (x) (hx : x ≠ 0) (w) : w ∈ L x ↔ (x, w) ∈ S := by
    simp only [L, dif_pos hx]
    exact (he x hx).self_of_nhds w
  have hl (x) (hx : x ≠ 0) : L =ᶠ[𝓝 x] T x hx := by
    filter_upwards [he x hx, eventually_ne_nhds hx] with y hy hy'
    exact Finset.ext fun z => (hm y hy' z).trans (hy z).symm
  refine ⟨L, hm, fun x hx => ⟨n x hx, (hl x hx).mono fun y hy => hy ▸ hn x hx y⟩, ?_⟩
  intro x hx
  have h := (eventually_eventually_nhds.mpr (hl x hx)).filter_mono generic_le_nhds
  filter_upwards [h, ha x hx] with y hy ha w
  apply (ha w).congr
  filter_upwards [continuous_fst.continuousAt.eventually hy] with z hz
  rw [hz]

end ZilberPink.Coordinates.Weierstrass
