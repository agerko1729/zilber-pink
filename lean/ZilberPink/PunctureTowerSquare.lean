import ZilberPink.PunctureTowerSites
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Retracting a moving punctured plane across a square

Compactness gives uniformly separated sites and a common strip
of close configurations at each height. Compose the local
displacements to carry the marked point and the complement of
the sites back to the first edge.
-/

namespace ZilberPink.PathCover.Slide

open Set Filter Function unitInterval
open scoped Topology

variable {J : I × I → Finset ℂ} {b : I × I → ℂ} {r : ℝ}

private def Similar (J : I × I → Finset ℂ) (b : I × I → ℂ) (r : ℝ) (x y : I) : Prop :=
  ∀ t, Close r (J (x,t)) (J (y,t)) ∧ Close r (J (y,t)) (J (x,t)) ∧ dist (b (x,t)) (b (y,t)) < r

private theorem strip (h : Branches J) (hc : Continuous b) (hr : 0 < r) (a : I) :
    ∃ l u : I, a ∈ Icc l u ∧ Icc l u ∈ 𝓝 a ∧ ∀ x ∈ Icc l u, ∀ y ∈ Icc l u, Similar J b r x y := by
  have he : ∀ᶠ z in 𝓝 (a,a), ∀ t ∈ (univ : Set I),
      Close r (J (z.1,t)) (J (z.2,t)) ∧ dist (b (z.1,t)) (b (z.2,t)) < r := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro t _
    have hu : ContinuousAt (fun p : (I × I) × I => ((p.1.1,p.2),(p.1.2,p.2))) ((a,a),t) := by fun_prop
    have hd : ContinuousAt (fun p : (I × I) × I => dist (b (p.1.1,p.2)) (b (p.1.2,p.2))) ((a,a),t) := by fun_prop
    exact (hu.eventually (h.close (a,t) hr)).and (hd.eventually_lt continuousAt_const (by simpa using hr))
  obtain ⟨V,hV,W,hW,hvw⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨l,u,ha,hl,hlu⟩ := exists_Icc_mem_subset_of_mem_nhds (inter_mem hV hW)
  refine ⟨l,u,ha,hl,fun x hx y hy t => ?_⟩
  have hv := hvw (a := (x,y)) ⟨(hlu hx).1,(hlu hy).2⟩ t (mem_univ t)
  have hw := hvw (a := (y,x)) ⟨(hlu hy).1,(hlu hx).2⟩ t (mem_univ t)
  exact ⟨hv.1,hw.1,hv.2⟩

private def Reaches (J : I × I → Finset ℂ) (b : I × I → ℂ) (a : I) : Prop :=
  ∃ H : C((I × I) × ℂ,ℂ), (∀ t z, H ((0,t),z) = z) ∧ ∀ s ≤ a, ∀ t,
    H ((s,t),b (s,t)) = b (0,t) ∧ ∀ z ∉ J (s,t), H ((s,t),z) ∉ J (0,t)

private theorem Reaches.extend (h : Branches J) (hb : ∀ t, b t ∈ J t) (hr : 0 < r) (hJ : ∀ t, Apart r (J t))
    {l u x y : I} (he : ∀ s ∈ Icc l u, ∀ t ∈ Icc l u, Similar J b r s t)
    (hx : x ∈ Icc l u) (hy : y ∈ Icc l u) (hR : Reaches J b x) : Reaches J b y := by
  obtain ⟨H,h₀,hH⟩ := hR
  let G : C((I × I) × ℂ,ℂ) :=
    { toFun := fun p => H ((min p.1.1 x,p.1.2),move r (J (max p.1.1 x,p.1.2)) (J (x,p.1.2)) p.2)
      continuous_toFun := by
        have hg : Continuous (fun p : (I × I) × ℂ => (((max p.1.1 x,p.1.2),(x,p.1.2)),p.2)) := by fun_prop
        exact H.continuous.comp ((by fun_prop : Continuous (fun p : (I × I) × ℂ => (min p.1.1 x,p.1.2))).prodMk
          ((h.continuous_move r).comp hg)) }
  have hle (s : I) (hs : s ≤ x) (t z) : G ((s,t),z) = H ((s,t),z) := by
    change H ((min s x,t),move r (J (max s x,t)) (J (x,t)) z) = _
    rw [min_eq_left hs,max_eq_right hs,same hr (hJ _)]
  refine ⟨G,fun t z => (hle 0 bot_le t z).trans (h₀ t z),fun s hs t => ?_⟩
  rcases le_total s x with hv | hv
  · simpa only [hle s hv] using hH s hv t
  have hge (z) : G ((s,t),z) = H ((x,t),move r (J (s,t)) (J (x,t)) z) := by
    change H ((min s x,t),move r (J (max s x,t)) (J (x,t)) z) = _
    rw [min_eq_right hv,max_eq_left hv]
  obtain ⟨hp,hq,hd⟩ := he s ⟨hx.1.trans hv,hs.trans hy.2⟩ x hx t
  constructor
  · rw [hge,(eq_iff hr (hJ _) (hJ _) hp (hb _) (hb _) hd _).mpr rfl,(hH x le_rfl t).1]
  intro z hz
  rw [hge]
  apply (hH x le_rfl t).2
  intro hm
  obtain ⟨w,hw,hd⟩ := hq _ hm
  rw [dist_comm] at hd
  have heq := (eq_iff hr (hJ _) (hJ _) hp hw hm hd z).mp rfl
  exact hz (heq.symm ▸ hw)

theorem retract_square (h : Branches J) (hc : Continuous b) (hb : ∀ t, b t ∈ J t) :
    ∃ H : C((I × I) × ℂ,ℂ), (∀ t z, H ((0,t),z) = z) ∧ ∀ s t,
      H ((s,t),b (s,t)) = b (0,t) ∧ ∀ z ∉ J (s,t), H ((s,t),z) ∉ J (0,t) := by
  obtain ⟨r,hr,hJ⟩ := h.separation
  have hloc : IsLocallyConstant (Reaches J b) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun a => ?_
    obtain ⟨l,u,ha,hl,he⟩ := strip h hc hr a
    filter_upwards [hl] with t ht
    exact propext ⟨Reaches.extend h hb hr hJ he ht ha,Reaches.extend h hb hr hJ he ha ht⟩
  have h₀ : Reaches J b 0 := by
    refine ⟨⟨Prod.snd,continuous_snd⟩,fun _ _ => rfl,fun s hs t => ?_⟩
    have he : s = 0 := le_antisymm hs bot_le
    subst s
    exact ⟨rfl,fun _ h => h⟩
  obtain ⟨H,hH,he⟩ := (hloc.apply_eq_of_preconnectedSpace 0 1).mp h₀
  exact ⟨H,hH,fun s => he s le_top⟩

private def Forward (J : I × I → Finset ℂ) (b : I × I → ℂ) (a : I) : Prop :=
  ∃ H : C((I × I) × ℂ,ℂ), (∀ t z, H ((0,t),z) = z) ∧ ∀ s ≤ a, ∀ t,
    H ((s,t),b (0,t)) = b (s,t) ∧ ∀ z ∉ J (0,t), H ((s,t),z) ∉ J (s,t)

private theorem Forward.extend (h : Branches J) (hb : ∀ t, b t ∈ J t) (hr : 0 < r) (hJ : ∀ t, Apart r (J t))
    {l u x y : I} (he : ∀ s ∈ Icc l u, ∀ t ∈ Icc l u, Similar J b r s t)
    (hx : x ∈ Icc l u) (hy : y ∈ Icc l u) (hR : Forward J b x) : Forward J b y := by
  obtain ⟨H,h₀,hH⟩ := hR
  let G : C((I × I) × ℂ,ℂ) :=
    { toFun := fun p => move r (J (x,p.1.2)) (J (max p.1.1 x,p.1.2)) (H ((min p.1.1 x,p.1.2),p.2))
      continuous_toFun := by
        have hg : Continuous (fun p : (I × I) × ℂ => ((x,p.1.2),(max p.1.1 x,p.1.2))) := by fun_prop
        have hh : Continuous (fun p : (I × I) × ℂ => ((min p.1.1 x,p.1.2),p.2)) := by fun_prop
        exact (h.continuous_move r).comp (hg.prodMk (H.continuous.comp hh)) }
  have hle (s : I) (hs : s ≤ x) (t z) : G ((s,t),z) = H ((s,t),z) := by
    change move r (J (x,t)) (J (max s x,t)) (H ((min s x,t),z)) = _
    rw [min_eq_left hs,max_eq_right hs,same hr (hJ _)]
  refine ⟨G,fun t z => (hle 0 bot_le t z).trans (h₀ t z),fun s hs t => ?_⟩
  rcases le_total s x with hv | hv
  · simpa only [hle s hv] using hH s hv t
  have hge (z) : G ((s,t),z) = move r (J (x,t)) (J (s,t)) (H ((x,t),z)) := by
    change move r (J (x,t)) (J (max s x,t)) (H ((min s x,t),z)) = _
    rw [min_eq_right hv,max_eq_left hv]
  obtain ⟨hp,hq,hd⟩ := he x hx s ⟨hx.1.trans hv,hs.trans hy.2⟩ t
  constructor
  · rw [hge,(hH x le_rfl t).1,(eq_iff hr (hJ _) (hJ _) hp (hb _) (hb _) hd _).mpr rfl]
  intro z hz
  rw [hge]
  intro hm
  obtain ⟨w,hw,hd⟩ := hq _ hm
  rw [dist_comm] at hd
  have heq := (eq_iff hr (hJ _) (hJ _) hp hw hm hd (H ((x,t),z))).mp rfl
  exact (hH x le_rfl t).2 z hz (heq.symm ▸ hw)

/-- Transport forward from the starting edge of a homotopy.
This allows the initial plane itself to vary along that edge. -/
theorem forward_square (h : Branches J) (hc : Continuous b) (hb : ∀ t, b t ∈ J t) :
    ∃ H : C((I × I) × ℂ,ℂ), (∀ t z, H ((0,t),z) = z) ∧ ∀ s t,
      H ((s,t),b (0,t)) = b (s,t) ∧ ∀ z ∉ J (0,t), H ((s,t),z) ∉ J (s,t) := by
  obtain ⟨r,hr,hJ⟩ := h.separation
  have hloc : IsLocallyConstant (Forward J b) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun a => ?_
    obtain ⟨l,u,ha,hl,he⟩ := strip h hc hr a
    filter_upwards [hl] with t ht
    exact propext ⟨Forward.extend h hb hr hJ he ht ha,Forward.extend h hb hr hJ he ha ht⟩
  have h₀ : Forward J b 0 := by
    refine ⟨⟨Prod.snd,continuous_snd⟩,fun _ _ => rfl,fun s hs t => ?_⟩
    have he : s = 0 := le_antisymm hs bot_le
    subst s
    exact ⟨rfl,fun _ h => h⟩
  obtain ⟨H,hH,he⟩ := (hloc.apply_eq_of_preconnectedSpace 0 1).mp h₀
  exact ⟨H,hH,fun s => he s le_top⟩

end ZilberPink.PathCover.Slide
