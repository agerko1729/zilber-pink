import ZilberPink.HeckeExcessRecover

/-!
# Synchronized matches outside countably many scalar periods
-/

namespace ZilberPink.Legendre.HeckeExcess

open Set Function Filter Coordinates PlaneGraph TopologicalSpace
open scoped Topology
noncomputable section

private theorem countable_exceptional (f : ℂ → ℂ) :
    {z | AnalyticAt ℂ f z ∧ f z = 0 ∧ ¬ ∀ᶠ t in 𝓝 z, f t = 0}.Countable := by
  let C := {z | AnalyticAt ℂ f z ∧ f z = 0 ∧ ¬ ∀ᶠ t in 𝓝 z, f t = 0}
  letI : DiscreteTopology C := by
    refine discreteTopology_subtype_iff'.mpr fun t ht => ?_
    have h := ht.1.eventually_eq_zero_or_eventually_ne_zero.resolve_left ht.2.2
    obtain ⟨O,hs,ho,ht'⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
    refine ⟨O,ho,Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨ht',ht⟩)⟩
    rintro z ⟨hz,hc⟩
    by_contra he
    exact hs hz he hc.2.1
  exact separableSpace_iff_countable.mp (inferInstanceAs (SeparableSpace C))

theorem exists_ratio {x y : ℂ} (hx : x ∉ twice) (hy : y ∉ twice) (hm : PeriodMatch x y) :
    ∃ G : MatchCurve, G.x = x ∧ G.y 0 = y ∧ ∃ e : RationalChange 2, G.betti = e.l := by
  obtain ⟨C,he,h₀,e,hm⟩ := PeriodSquare.graph_of_match hx hy hm
  let f := fun t : ℂ => C.x+t
  have ha : AnalyticAt ℂ f 0 := analyticAt_const.add analyticAt_id
  have hh : f 0 ∉ twice := by simpa [f,he] using hx
  have ht := (wedge_iff ha C.analytic hh C.hy e.l).mpr (by simpa only [f,add_zero] using hm)
  let G : MatchCurve := ⟨C.x,C.y,C.hx,C.hy,C.analytic,e.l,1,Matrix.det_ne_zero_of_right_inverse e.lv,by simp,ht⟩
  exact ⟨G,he,h₀,e,by simp [G,MatchCurve.betti]⟩

variable {k : ℕ}

def track (p : PrimeChart.Pol k) (e : Fin k → RationalChange 2) (z : ℂ) :=
  MvPolynomial.eval (fun i => HeckeDrive.value (run (e i).l z)) p

theorem track_identity {x : ℂ} {G : Family k} {e : Fin k → RationalChange 2}
    (hg : ∀ i, (G i).x = x) (he : ∀ i, (G i).betti = (e i).l) (p : PrimeChart.Pol k) :
    AnalyticAt ℂ (track p e) ((Patch.pick x).value x) ∧
      ∀ᶠ t in 𝓝 0, track p e ((Patch.pick x).value (x+t)) = MvPolynomial.eval (values G t) p := by
  let a := Patch.pick x
  let P i := Patch.pick ((G i).y 0)
  have hu i := mem_pick (G i).hy
  have hd (i) := Matrix.det_ne_zero_of_right_inverse (e i).lv
  have hm (i) : ∀ᶠ t in 𝓝 0, Matches (e i).l (a.value (x+t)) ((P i).value ((G i).y t)) := by
    simpa only [he,hg] using (G i).betti_matches
  have ha (i) : AnalyticAt ℂ (fun z => HeckeDrive.value (run (e i).l z)) (a.value x) := by
    have hh := (hm i).self_of_nhds
    rw [add_zero] at hh
    have ht : 0 < (run (e i).l (a.value x)).im := by rw [run_eq hh (hd i)]; exact (P i).positive_value (hu i)
    exact (value_modular.analytic _ ht).comp (regular (hh.denom_ne (hd i)))
  refine ⟨AnalyticAt.aeval_mvPolynomial ha p,?_⟩
  have hv (i) : ∀ᶠ t in 𝓝 0, HeckeDrive.value (run (e i).l (a.value (x+t))) = values G t i := by
    filter_upwards [hm i,(G i).analytic.continuousAt.eventually ((P i).isOpen.mem_nhds (hu i))] with t ht ht'
    rw [run_eq ht (hd i)]
    exact Delta.J_patch _ ht'
  exact (eventually_all.mpr hv).mono fun t ht => congrArg (fun b => MvPolynomial.eval b p) (funext ht)

theorem exists_test_orbit (p : PrimeChart.Pol k) :
    ∃ x : ℂ, x ∉ twice ∧ ∀ y : Vec k, (∀ i, y i ∉ twice) → (∀ i, PeriodMatch x (y i)) →
      MvPolynomial.eval (jInvariant ∘ y) p = 0 → ∃ G ∈ graphs p, ∀ i, (G i).y 0 = y i := by
  let C := ⋃ e : Fin k → RationalChange 2,
    {z | AnalyticAt ℂ (track p e) z ∧ track p e z = 0 ∧ ¬ ∀ᶠ t in 𝓝 z, track p e t = 0}
  have hc : C.Countable := countable_iUnion fun e => countable_exceptional (track p e)
  obtain ⟨w,hw⟩ := ((hc.image HeckeDrive.value).dense_compl ℂ).nonempty
  obtain ⟨x,h₁,h₂,rfl⟩ := exists_jInvariant w
  have hx : x ∉ twice := by simp [twice,h₁,h₂]
  let a := Patch.pick x
  have hn : a.value x ∉ C := fun h => hw ⟨_,h,Delta.J_patch _ (mem_pick hx)⟩
  refine ⟨x,hx,fun y hy hm hp => ?_⟩
  choose G hG he b hb using fun i => exists_ratio hx (hy i) (hm i)
  obtain ⟨ha,ht⟩ := track_identity hG hb p
  have h₀ : track p b (a.value x) = 0 := by
    have hh := ht.self_of_nhds
    rw [add_zero,show values G 0 = jInvariant ∘ y from funext fun i => congrArg jInvariant (he i)] at hh
    exact hh.trans hp
  have hv : ∀ᶠ z in 𝓝 (a.value x), track p b z = 0 := by
    by_contra h
    exact hn (mem_iUnion.mpr ⟨b,ha,h₀,h⟩)
  have hu : Tendsto (fun t : ℂ => a.value (x+t)) (𝓝 0) (𝓝 (a.value x)) :=
    (a.analytic_value (mem_pick hx)).continuousAt.tendsto.comp
      (by simpa using (show ContinuousAt (fun t : ℂ => x+t) 0 by fun_prop).tendsto)
  exact ⟨G,⟨fun i j => (hG i).trans (hG j).symm,
    (ht.and (hu.eventually hv)).mono fun _ h => h.1.symm.trans h.2,fun i => ⟨b i,hb i⟩⟩,he⟩

end
end ZilberPink.Legendre.HeckeExcess
