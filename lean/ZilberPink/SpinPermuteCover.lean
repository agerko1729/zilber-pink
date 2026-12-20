import ZilberPink.ResolutionFace
import ZilberPink.Generic

/-! A countable cover by analytic zero loci reduces to a finite cover of the germ. -/

namespace ZilberPink.Coordinates.ScalarIncidence

open Set Function Filter
open scoped Topology
noncomputable section

variable {d : ℕ}

private theorem exists_avoiding_filter {α ι : Type} (l : Filter α) (S : α → Prop) (Q : ι → α → Prop)
    (h : ∀ F : Finset ι, ¬ ∀ᶠ y in l, S y → ∃ i ∈ F, Q i y) :
    ∃ L : Ultrafilter α, (L : Filter α) ≤ l ∧ (∀ᶠ y in (L : Filter α), S y) ∧
      ∀ i, ∀ᶠ y in (L : Filter α), ¬ Q i y := by
  classical
  let R (F : Finset ι) := {y | S y ∧ ∀ i ∈ F, ¬ Q i y}
  let U (F : Finset ι) := l ⊓ 𝓟 (R F)
  have hu : Antitone U := fun _ _ h => inf_le_inf_left l
    (principal_mono.mpr fun _ hy => ⟨hy.1,fun _ hi => hy.2 _ (h hi)⟩)
  have hd : Directed (· ≥ ·) U := fun i j => ⟨i ∪ j,hu Finset.subset_union_left,hu Finset.subset_union_right⟩
  haveI : (⨅ F, U F).NeBot := iInf_neBot_of_directed' hd fun F => by
    apply frequently_mem_iff_neBot.mp
    refine (not_eventually.mp (h F)).mono fun y hy => ?_
    push Not at hy
    exact hy
  obtain ⟨L,hL⟩ := exists_ultrafilter_le (⨅ F, U F)
  have he (F) : (L : Filter α) ≤ U F := hL.trans (iInf_le _ F)
  have hm (F) : ∀ᶠ y in (L : Filter α), y ∈ R F := le_principal_iff.mp ((he F).trans inf_le_right)
  exact ⟨L,(he ∅).trans inf_le_left,(hm ∅).mono fun _ h => h.1,
    fun i => (hm {i}).mono fun _ h => h.2 i (Finset.mem_singleton_self _)⟩

theorem finite_cover {ι κ : Type} [Countable ι] {x : Vec d} {f : Vec d → ℂ} (hf : AnalyticAt ℂ f x)
    (q : ι → κ → Vec d → ℂ) (hq : ∀ i j y, AnalyticAt ℂ (q i j) y)
    (h : ∀ᶠ y in 𝓝 x, f y = 0 → ∃ i, ∀ j, q i j y = 0) :
    ∃ F : Finset ι, ∀ᶠ y in 𝓝 x, f y = 0 → ∃ i ∈ F, ∀ j, q i j y = 0 := by
  classical
  by_contra hn
  obtain ⟨L,hL,hl,hn⟩ := exists_avoiding_filter (𝓝 x) (fun y => f y = 0) (fun i y => ∀ j, q i j y = 0)
    (not_exists.mp hn)
  obtain ⟨k,g,_,hg,h₀,hm,ht⟩ := ComplexGerms.exists_punctured_lift hL {f} (by simpa using hf)
  have hz : ∀ᶠ y in 𝓝 (0:Vec k), f (g y) = 0 := by
    rcases ht f (Finset.mem_singleton_self _) with h|h
    · exact h
    have hh : ∀ᶠ y in (L : Filter (Vec d)), f y ≠ 0 :=
      hm (eventually_map.mpr (eventually_nhdsWithin_iff.mpr h))
    obtain ⟨_,hu,hv⟩ := (hl.and hh).exists
    exact (hv hu).elim
  have hv : ∀ᶠ y in 𝓝 (0:Vec k), AnalyticAt ℂ g y ∧ ∃ i, ∀ j, q i j (g y) = 0 :=
    hg.eventually_analyticAt.and (( (h₀ ▸ hg.continuousAt.tendsto).eventually h).and hz |>.mono fun _ hu => hu.1 hu.2)
  obtain ⟨r,hr,hv⟩ := Metric.mem_nhds_iff.mp hv
  let U := Metric.ball (0:Vec k) r
  letI : Nonempty U := ⟨⟨0,Metric.mem_ball_self hr⟩⟩
  have ha (i j) : AnalyticOnNhd ℝ (q i j ∘ g) U := fun y hy => ((hq i j _).comp (hv hy).1).restrictScalars
  obtain ⟨t,ht⟩ := (dense_common_vanishing Metric.isOpen_ball (convex_ball _ _).isPreconnected _ ha).nonempty
  obtain ⟨i,hi⟩ := (hv t.property).2
  have he : ∀ᶠ y in 𝓝 (0:Vec k), ∀ j, q i j (g y) = 0 :=
    (Metric.eventually_nhds_iff.mpr ⟨r,hr,fun _ hy => ht i hi _ hy⟩)
  have hq' : ∀ᶠ y in (L : Filter (Vec d)), ∀ j, q i j y = 0 :=
    hm (eventually_map.mpr (he.filter_mono nhdsWithin_le_nhds))
  obtain ⟨_,hh,he⟩ := (hq'.and (hn i)).exists
  exact he hh

end
end ZilberPink.Coordinates.ScalarIncidence
