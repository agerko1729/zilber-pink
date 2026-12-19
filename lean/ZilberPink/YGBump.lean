import ZilberPink.YGRegular
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Decomposing a compact test by smooth cutoffs

Remove one chart at a time by multiplying the remainder
by one minus a cutoff which equals one on a neighborhood.
-/

namespace ZilberPink.Energy.PlaneAtlas

open Set Filter Metric Function
open scoped Topology ContDiff

variable {Ω : Type*} [TopologicalSpace Ω] [T2Space Ω] (A : PlaneAtlas Ω)

theorem exists_bump (x : Ω) : ∃ φ : Ω → ℝ, A.Smooth φ ∧ HasCompactSupport φ ∧
    tsupport φ ⊆ (A.chart x).region ∧ φ =ᶠ[𝓝 x] 1 := by
  classical
  let T := A.chart x
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (T.open_domain.mem_nhds (T.project (A.mem x)))
  let b : ContDiffBump (A.proj x) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let φ := T.region.indicator (fun y => b (A.proj y))
  let K := T.lift '' closedBall (A.proj x) r
  have hk : IsCompact K := (isCompact_closedBall _ _).image T.cont
  have ht : tsupport φ ⊆ K := by
    refine closure_minimal ?_ hk.isClosed
    intro y hy
    have hmem : y ∈ T.region := by
      by_contra h
      exact hy (indicator_of_notMem h _)
    have he : b (A.proj y) ≠ 0 := by simpa only [mem_support,φ,indicator_of_mem hmem] using hy
    have hb : A.proj y ∈ tsupport b := subset_closure he
    rw [b.tsupport_eq] at hb
    exact ⟨_,hb,T.recover hmem⟩
  have hf : tsupport φ ⊆ T.region := ht.trans (image_mono hs)
  refine ⟨φ,?_,hk.of_isClosed_subset (isClosed_tsupport _) ht,hf,?_⟩
  · intro y
    let S := A.chart y
    by_cases hy : y ∈ T.region
    · refine b.contDiffAt.congr_of_eventuallyEq ?_
      have hh : S.lift (A.proj y) ∈ T.region := by rwa [S.recover (A.mem y)]
      filter_upwards [S.open_domain.mem_nhds (S.project (A.mem y)),
        S.cont.continuousAt (T.open_image.mem_nhds hh)] with z hz ht'
      change φ (S.lift z) = b z
      have hh' : S.lift z ∈ T.region := ht'
      unfold φ
      rw [indicator_of_mem hh',S.proj z hz]
    · have hh : S.lift (A.proj y) ∉ tsupport φ := by rw [S.recover (A.mem y)]; exact fun h => hy (hf h)
      exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
        ((notMem_tsupport_iff_eventuallyEq.mp hh).comp_tendsto S.cont.continuousAt)
  · filter_upwards [T.open_image.mem_nhds (A.mem x),A.cont.continuousAt.eventually b.eventuallyEq_one] with y hy he
    exact (indicator_of_mem hy _).trans he

theorem compact_test_induction {P : (Ω → ℝ) → Prop}
    (h₀ : P 0) (hadd : ∀ f g, P f → P g → P (fun x => f x + g x))
    (hchart : ∀ i f, A.Regular f → HasCompactSupport f → tsupport f ⊆ (A.chart i).region → P f)
    {q : Ω → ℝ} (hq : A.Regular q) (hc : HasCompactSupport q) : P q := by
  classical
  choose φ hφ hcφ htφ hone using A.exists_bump
  let U (x : Ω) := interior {y | φ x y = 1}
  obtain ⟨s,hs⟩ := (show IsCompact (tsupport q) from hc).elim_finite_subcover U (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion_of_mem x (mem_interior_iff_mem_nhds.mpr (hone x)))
  suffices ∀ f, A.Regular f → HasCompactSupport f → (tsupport f ⊆ ⋃ i ∈ s, U i) → P f by
    exact this q hq hc hs
  clear hs
  induction s using Finset.induction with
  | empty =>
    intro f _ _ ht
    have he : tsupport f = ∅ := by simpa using ht
    have hf : f = 0 := funext fun x => image_eq_zero_of_notMem_tsupport (by simp [he])
    rwa [hf]
  | @insert i s _ ih =>
    intro f hf hcomp hcov
    let g := fun x => f x * φ i x
    let h := fun x => f x * (1 - φ i x)
    have hg : tsupport g ⊆ tsupport (φ i) := tsupport_mul_subset_right
    have hh : tsupport h ⊆ tsupport f := tsupport_mul_subset_left
    have hr : tsupport h ⊆ ⋃ j ∈ s, U j := by
      intro x hx
      obtain ⟨j,hj,hx'⟩ := mem_iUnion₂.mp (hcov (hh hx))
      rcases Finset.mem_insert.mp hj with he | hj
      · subst j
        have hv : h =ᶠ[𝓝 x] 0 := by
          filter_upwards [mem_interior_iff_mem_nhds.mp hx'] with z hz
          change φ i z = 1 at hz
          simp [h,hz]
        exact (notMem_tsupport_iff_eventuallyEq.mpr hv hx).elim
      · exact mem_iUnion₂_of_mem hj hx'
    have h₁ := hchart i g (hf.mul (hφ i).regular) ((hcφ i).of_isClosed_subset (isClosed_tsupport _) hg)
      (hg.trans (htφ i))
    have h₂ := ih h (hf.mul (hφ i).one_sub.regular) (hcomp.of_isClosed_subset (isClosed_tsupport _) hh) hr
    have he : f = fun x => g x + h x := by funext x; unfold g h; ring
    rw [he]
    exact hadd g h h₁ h₂

end ZilberPink.Energy.PlaneAtlas
