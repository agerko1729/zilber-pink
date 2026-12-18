import ZilberPink.AnalyticGraph
import ZilberPink.ConstantRank

/-!
# From an injective projection to holomorphic coordinates

Arbitrarily close immersive plots force the projected germ to
fill the parameter space. At a point of maximum derivative rank
of an injective holomorphic map, its constant-rank section is a
left inverse.
-/

namespace ZilberPink.Coordinates

open ComplexGerms Filter Module Set
open scoped Topology

variable {d n : ℕ} {x : Vec d}

theorem exists_injective_projection {g : Vec d → Vec n} (ha : AnalyticAt ℂ g x)
    (hi : Function.Injective (fderiv ℂ g x)) :
    ∃ π : Vec n →L[ℂ] Vec d, ∃ U ∈ 𝓝 x, InjOn (π ∘ g) U := by
  let L := fderiv ℂ g x
  let π := LinearMap.toContinuousLinearMap L.toLinearMap.leftInverse
  have he : π.comp L = (ContinuousLinearEquiv.refl ℂ (Vec d)).toContinuousLinearMap :=
    ContinuousLinearMap.ext fun v => LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hi) v
  have hd : HasStrictFDerivAt (π ∘ g) (ContinuousLinearEquiv.refl ℂ (Vec d)).toContinuousLinearMap x := by
    rw [← he]
    exact π.hasStrictFDerivAt.comp x ha.hasStrictFDerivAt
  refine ⟨π, _, hd.eventually_left_inverse, ?_⟩
  intro t ht u hu he
  exact ht.symm.trans ((congrArg _ he).trans hu)

private theorem interior_nonempty {f : Vec d → Vec d} {U T : Set (Vec d)}
    (ha : AnalyticAt ℂ f x) (hu : U ∈ 𝓝 x) (hi : InjOn f U) (ht : ∀ᶠ y in 𝓝 x, f y ∈ T) :
    (interior T).Nonempty := by
  classical
  obtain ⟨B, hB, ho, hx⟩ := mem_nhds_iff.mp (ha.eventually_analyticAt.and (Filter.inter_mem hu ht))
  let r := fun y => finrank ℂ (fderiv ℂ f y).toLinearMap.range
  let P := fun k => ∃ y ∈ B, r y = k
  have hb (y) : r y ≤ finrank ℂ (Vec d) := Submodule.finrank_le _
  obtain ⟨y, hy, hk⟩ := Nat.findGreatest_spec (hb x) (show P (r x) from ⟨x, hx, rfl⟩)
  have hr : ∀ᶠ z in 𝓝 y, r z ≤ r y := by
    filter_upwards [ho.mem_nhds hy] with z hz
    rw [hk]
    exact Nat.le_findGreatest (hb z) (show P (r z) from ⟨z, hz, rfl⟩)
  have hf : AnalyticAt ℂ f y := (hB hy).1
  obtain ⟨L, g, hg, he, _, hh⟩ := ConstantRank.exists_slice hf hr
  let q := g ∘ L
  have hq : AnalyticAt ℂ q (f y) := hg.comp (L.analyticAt _)
  have hc : q (f y) = y := he
  have hn : ∀ᶠ z in 𝓝 y, q (f z) ∈ B :=
    (hq.comp hf).continuousAt (ho.mem_nhds (by rwa [Function.comp_apply, hc]))
  have hleft : q ∘ f =ᶠ[𝓝 y] id := by
    filter_upwards [ho.mem_nhds hy, hn, hh] with z hz hz' he
    exact hi (hB hz').2.1 (hB hz).2.1 he.symm
  have hinj : Function.Injective (fderiv ℂ f y) := by
    have h : Function.Injective (fderiv ℂ (q ∘ f) y) := by
      rw [hleft.fderiv_eq, fderiv_id]
      exact Function.injective_id
    rw [fderiv_comp _ hq.differentiableAt hf.differentiableAt] at h
    exact fun _ _ he => h (congrArg (fderiv ℂ q (f y)) he)
  have hsur : (fderiv ℂ f y).range = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hinj)
  refine ⟨f y, mem_interior_iff_mem_nhds.mpr ?_⟩
  rw [← hf.hasStrictFDerivAt.map_nhds_eq_of_surj hsur, Filter.mem_map]
  exact mem_of_superset (ho.mem_nhds hy) fun _ hz => (hB hz).2.2

private theorem mem_nhds_of_interior {T : Set (Vec d)} (ha : ZerosAt T x)
    (h : ∀ U ∈ 𝓝 x, (interior (T ∩ U)).Nonempty) : T ∈ 𝓝 x := by
  obtain ⟨F, hf, he⟩ := ha
  have hz : ∀ᶠ z in 𝓝 x, ∀ f ∈ F, f z = 0 := by
    apply (eventually_all_finset F).mpr
    intro f hm
    by_contra! hn
    obtain ⟨y, hy⟩ := h _ (he.and (eventually_nontrivial (hf f hm) hn))
    have hy' := (interior_subset hy).2.2
    obtain ⟨z, hz, ht, he, _⟩ := (hy'.and_eventually (mem_interior_iff_mem_nhds.mp hy)).exists
    exact hz (he.mp ht f hm)
  exact (he.and hz).mono fun _ h => h.1.mpr h.2

theorem exists_section_of_injOn {π : Vec n →L[ℂ] Vec d} {A : Set (Vec n)} {w : Vec n}
    (ha : ZerosAt A w) (hm : w ∈ A) (hi : InjOn π A)
    (hd : ∀ U ∈ 𝓝 w, ∃ g : Vec d → Vec n, AnalyticAt ℂ g 0 ∧
      Function.Injective (fderiv ℂ g 0) ∧ ∀ᶠ t in 𝓝 0, g t ∈ A ∩ U) :
    ∃ q : Vec d → Vec n, AnalyticAt ℂ q (π w) ∧ q (π w) = w ∧
      ∀ᶠ t in 𝓝 (π w), q t ∈ A ∧ π (q t) = t := by
  classical
  let S := {u : Vec d × Vec n | u.2 ∈ A ∧ π u.2 = u.1}
  let F := fun (i : Fin d) (u : Vec d × Vec n) => π u.2 i - u.1 i
  have hF : ZerosAt {u : Vec d × Vec n | π u.2 = u.1} (π w, w) := by
    refine ⟨Finset.univ.image F, ?_, .of_forall fun u => ?_⟩
    · rintro _ hf
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
      exact (analyticAt_pi_iff.mp ((π.analyticAt _).comp analyticAt_snd) i).sub
        (analyticAt_pi_iff.mp analyticAt_fst i)
    · simp only [mem_setOf_eq, Finset.forall_mem_image, Finset.mem_univ, true_implies, F,
        sub_eq_zero, funext_iff]
  have hS : ZerosAt S (π w, w) := (ha.preimage analyticAt_snd rfl).inter hF
  have hI : InjOn Prod.fst S := fun _ hp _ hq he =>
    Prod.ext he (hi hp.1 hq.1 (hp.2.trans (he.trans hq.2.symm)))
  apply exists_analytic_graph hS ⟨hm, rfl⟩ hI
  intro T hT ht
  refine mem_nhds_of_interior hT fun U hU => ?_
  have hn : ∀ᶠ v in 𝓝 w, v ∈ A → π v ∈ T ∩ U := by
    filter_upwards [((π.continuous.prodMk continuous_id).tendsto w).eventually ht,
      (π.continuous.tendsto w).eventually hU] with v hv hu h
    exact ⟨hv ⟨h, rfl⟩, hu⟩
  obtain ⟨g, hg, hg', hl⟩ := hd _ hn
  obtain ⟨L, V, hV, hL⟩ := exists_injective_projection hg hg'
  have hπ : InjOn (π ∘ g) (V ∩ g ⁻¹' A) := by
    intro t ht t' ht' he
    exact hL ht.1 ht'.1 (congrArg L (hi ht.2 ht'.2 he))
  exact interior_nonempty ((π.analyticAt _).comp hg)
    (inter_mem hV (hl.mono fun _ h => h.1)) hπ (hl.mono fun _ h => h.2 h.1)

end ZilberPink.Coordinates
