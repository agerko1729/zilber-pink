import ZilberPink.PunctureTowerSlide

/-!
# Continuous configurations of marked points in the plane
-/

namespace ZilberPink.PathCover.Slide

open Set Filter Function Coordinates PolynomialOpen
open scoped Topology

def Branches {X : Type*} [TopologicalSpace X] (J : X → Finset ℂ) : Prop :=
  ∀ x, ∃ g : (J x) → X → ℂ, (∀ j, ContinuousAt (g j) x ∧ g j x = j.val) ∧
    ∀ᶠ y in 𝓝 x, J y = Finset.univ.image (fun j => g j y)

variable {X : Type*} [TopologicalSpace X] {J : X → Finset ℂ} (h : Branches J)

theorem Branches.apart (h : Branches J) (x : X) :
    ∀ᶠ t in 𝓝 ((0:ℝ),x), Apart t.1 (J t.2) := by
  obtain ⟨g,hg,he⟩ := h x
  have hh : ∀ᶠ t in 𝓝 ((0:ℝ),x), ∀ j k, j ≠ k → 8*t.1 < dist (g j t.2) (g k t.2) := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    by_cases hjk : j = k
    · exact Eventually.of_forall fun _ h => (h hjk).elim
    have hc : ContinuousAt (fun t : ℝ × X => dist (g j t.2) (g k t.2)) (0,x) :=
      ((hg j).1.comp_of_eq continuous_snd.continuousAt rfl).dist ((hg k).1.comp_of_eq continuous_snd.continuousAt rfl)
    have ha : ContinuousAt (fun t : ℝ × X => 8 * t.1) (0,x) := by fun_prop
    exact (ha.eventually_lt hc (by simp [(hg j).2,(hg k).2,Subtype.coe_ne_coe.mpr hjk])).mono fun _ ht _ => ht
  filter_upwards [hh,continuous_snd.continuousAt.eventually he] with t ht he'
  rw [he']
  intro a ha b hb hn
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hb
  exact ht j k (fun h => hn (h ▸ rfl))

theorem Branches.separation [CompactSpace X] (h : Branches J) : ∃ r : ℝ, 0 < r ∧ ∀ x, Apart r (J x) := by
  have he : ∀ᶠ r in 𝓝 (0:ℝ), ∀ x ∈ (univ : Set X), Apart r (J x) := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    exact fun x _ => h.apart x
  obtain ⟨r,hr,hx⟩ := (eventually_mem_nhdsWithin.and (he.filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  exact ⟨r,hr,fun x => hx x (mem_univ x)⟩

theorem Branches.close (h : Branches J) (x : X) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ t in 𝓝 (x,x), Close r (J t.1) (J t.2) := by
  obtain ⟨g,hg,he⟩ := h x
  have hh : ∀ᶠ t in 𝓝 (x,x), ∀ j, dist (g j t.1) (g j t.2) < r := by
    refine eventually_all.mpr fun j => ?_
    have hc : ContinuousAt (fun t : X × X => dist (g j t.1) (g j t.2)) (x,x) :=
      ((hg j).1.comp_of_eq continuous_fst.continuousAt rfl).dist ((hg j).1.comp_of_eq continuous_snd.continuousAt rfl)
    exact hc.eventually_lt continuousAt_const (by simpa using hr)
  filter_upwards [hh,continuous_fst.continuousAt.eventually he,continuous_snd.continuousAt.eventually he] with t ht h₁ h₂
  rw [h₁,h₂]
  intro a ha
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
  exact ⟨_,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,ht j⟩

private theorem Branches.injective (h : Branches J) (x : X) :
    ∃ g : (J x) → X → ℂ, (∀ j, ContinuousAt (g j) x) ∧
      ∀ᶠ y in 𝓝 x, J y = Finset.univ.image (fun j => g j y) ∧ Injective (fun j => g j y) := by
  obtain ⟨g,hg,he⟩ := h x
  refine ⟨g,fun j => (hg j).1,he.and (eventually_all.mpr fun j => eventually_all.mpr fun k => ?_)⟩
  by_cases hjk : j = k
  · exact Eventually.of_forall fun _ _ => hjk
  have hn : g j x - g k x ≠ 0 := by rw [(hg j).2,(hg k).2]; exact sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hjk)
  exact (((hg j).1.sub (hg k).1).eventually_ne hn).mono fun y hy hh => (hy (sub_eq_zero.mpr hh)).elim

theorem Branches.continuous_move (h : Branches J) (r : ℝ) :
    Continuous (fun t : (X × X) × ℂ => move r (J t.1.1) (J t.1.2) t.2) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨g,hg,he⟩ := h.injective t.1.1
  obtain ⟨w,hw,hv⟩ := h.injective t.1.2
  have hc : ContinuousAt (fun s : (X × X) × ℂ => s.2 + ∑ i, ∑ j,
      (cap r (g i s.1.1) s.2 * cap r (g i s.1.1) (w j s.1.2)) • (w j s.1.2 - g i s.1.1)) t := by
    unfold cap
    fun_prop
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [(continuous_fst.comp continuous_fst).continuousAt.eventually he,
    (continuous_snd.comp continuous_fst).continuousAt.eventually hv] with s hs hv'
  simp only [comp_apply] at hs hv'
  rw [move,hs.1,hv'.1,Finset.sum_image hs.2.injOn]
  simp only [Finset.sum_image hv'.2.injOn]

end ZilberPink.PathCover.Slide
