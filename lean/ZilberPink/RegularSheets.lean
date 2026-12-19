import ZilberPink.ExtendedSheets
import ZilberPink.OrbitSymmetric
import ZilberPink.RegularGerm

/-!
# Regular points of finite analytic sheets

A singleton cluster is a holomorphic graph. Conversely, a
projection injective on the germ rules out repeated entries
by separation at nearby parameters. A regular germ admits a
tangent parametrization testing this local injectivity.
-/

namespace ZilberPink

open Set Filter Function Coordinates ComplexGerms
open scoped Topology

variable {n k : ℕ} {S : Set (Vec n)} {x y : Vec n} {π : Vec n →L[ℂ] Vec k}

namespace Coordinates.ExtendedSheets

variable (L : ExtendedSheets S x π)

theorem exists_graph_of_unique (hy : y ∈ S ∩ L.V) (hu : π y ∈ L.U) (hi : ∃! i, L.G i (π y) = y) :
    ∃ g : Vec k → Vec n, AnalyticAt ℂ g (π y) ∧ g (π y) = y ∧
      (∀ᶠ u in 𝓝 (π y), g u ∈ S ∧ π (g u) = u) ∧ ∀ᶠ z in 𝓝 y, z ∈ S → g (π z) = z := by
  obtain ⟨i, hi, hj⟩ := hi
  obtain ⟨e, he, hc⟩ := L.exists_reordering (π y) hu
  let H := fun j u => L.G (e u j) u
  have h₀ (j) : H j (π y) = L.G j (π y) := by simp [H, he]
  have hiy : H i (π y) = y := (h₀ i).trans hi
  have hm : OrbitSymmetric.BoundedMoments H (π y) := by
    intro b
    apply (L.analytic_moments (fun j => (b j).val) _ hu).congr
    exact .of_forall fun t => (Equiv.sum_comp (e t) (fun l => ∏ j, L.G l t j ^ (b j).val)).symm
  have ha : AnalyticAt ℂ (H i) (π y) := by
    apply analyticAt_pi_iff.mpr
    intro l
    apply analyticAt_of_orbitCluster hc hm i (f := fun z => z l) (analyticAt_pi_iff.mp analyticAt_id l)
    intro j h
    have heq : j = i := hj j ((h₀ j).symm.trans (h.trans hiy))
    subst j
    exact .of_forall fun _ => rfl
  refine ⟨H i, ha, hiy, ?_, ?_⟩
  · filter_upwards [L.open_U.mem_nhds hu] with u hu
    exact ⟨(L.mem_fiber hu (e u i)).1.1, (L.mem_fiber hu (e u i)).2⟩
  have hsep : ∀ᶠ z in 𝓝 y, ∀ j, H j (π z) = z → j = i := by
    apply eventually_all.mpr
    intro j
    by_cases h : j = i
    · exact .of_forall fun _ _ => h
    have hn : H j (π y) ≠ y := fun he => h (hj _ ((h₀ j).symm.trans he))
    have hd : ContinuousAt (fun z => H j (π z) - z) y :=
      ((hc j).comp π.continuous.continuousAt).sub continuousAt_id
    filter_upwards [hd.eventually_ne (sub_ne_zero.mpr hn)] with z hz he
    exact (hz (sub_eq_zero.mpr he)).elim
  filter_upwards [hsep, L.open_V.mem_nhds hy.2, π.continuous.continuousAt (L.open_U.mem_nhds hu)]
    with z hsep hv hu hz
  have h : z ∈ {v ∈ S ∩ L.V | π v = π z} := ⟨⟨hz, hv⟩, rfl⟩
  rw [L.covers _ hu] at h
  obtain ⟨j, hj⟩ := h
  obtain ⟨l, rfl⟩ := (e (π z)).surjective j
  rwa [hsep l hj] at hj

theorem regularAt_of_unique (hy : y ∈ S ∩ L.V) (hu : π y ∈ L.U) (hi : ∃! i, L.G i (π y) = y) :
    RegularAt S y k := by
  obtain ⟨g, hg, h₀, hm, he⟩ := L.exists_graph_of_unique hy hu hi
  let ι := fun t : Vec k => t + π y
  have hι : AnalyticAt ℂ ι 0 := analyticAt_id.add analyticAt_const
  have hι₀ : ι 0 = π y := zero_add _
  refine ⟨g ∘ ι, fun z => π z - π y, hg.comp_of_eq hι hι₀,
    (π.analyticAt _).sub analyticAt_const, (congrArg g hι₀).trans h₀, ?_, ?_⟩
  · have ht : Tendsto ι (𝓝 0) (𝓝 (π y)) := hι₀ ▸ hι.continuousAt.tendsto
    filter_upwards [ht.eventually hm] with t ht
    exact ⟨ht.1, by simp only [comp_apply, ht.2, ι, add_sub_cancel_right]⟩
  simpa only [comp_apply, ι, sub_add_cancel] using he

theorem unique_of_injOn (hy : y ∈ S ∩ L.V) (hu : π y ∈ L.U)
    (hi : ∃ W ∈ 𝓝 y, InjOn π (S ∩ W)) : ∃! i, L.G i (π y) = y := by
  obtain ⟨W, hW, hπ⟩ := hi
  have h : y ∈ {z ∈ S ∩ L.V | π z = π y} := ⟨hy, rfl⟩
  rw [L.covers _ hu] at h
  obtain ⟨i, hi⟩ := h
  refine ⟨i, hi, fun j hj => ?_⟩
  obtain ⟨e, he, hc⟩ := L.exists_reordering (π y) hu
  have hm (l : Fin L.N) (hl : L.G l (π y) = y) : ∀ᶠ t in 𝓝 (π y), L.G (e t l) t ∈ W := by
    have h₀ : L.G (e (π y) l) (π y) = y := by simpa [he] using hl
    have ht : W ∈ 𝓝 (L.G (e (π y) l) (π y)) := by rwa [h₀]
    exact hc l ht
  obtain ⟨t, ht, hu, hi, hj⟩ := ((L.frequently_injective _ hu).and_eventually
    ((L.open_U.eventually_mem hu).and ((hm i hi).and (hm j hj)))).exists
  have hi' := L.mem_fiber hu (e t i)
  have hj' := L.mem_fiber hu (e t j)
  exact (e t).injective (ht (hπ ⟨hj'.1.1, hj⟩ ⟨hi'.1.1, hi⟩ (hj'.2.trans hi'.2.symm)))

theorem unique_iff_injOn (hy : y ∈ S ∩ L.V) (hu : π y ∈ L.U) :
    (∃! i, L.G i (π y) = y) ↔ ∃ W ∈ 𝓝 y, InjOn π (S ∩ W) := by
  refine ⟨fun hi => ?_, L.unique_of_injOn hy hu⟩
  obtain ⟨g, _, _, _, he⟩ := L.exists_graph_of_unique hy hu hi
  exact ⟨_, he, fun _ ha _ hb h => (ha.2 ha.1).symm.trans ((congrArg g h).trans (hb.2 hb.1))⟩

end Coordinates.ExtendedSheets

namespace ComplexGerms.RegularAt

/-- The derivative of any regular parametrization detects
projections injective on the germ. -/
theorem tangent_of_parametrization {ψ : Vec k → Vec n} {q : Vec n → Vec k}
    (hψ : AnalyticAt ℂ ψ 0) (hq : AnalyticAt ℂ q y) (h₀ : ψ 0 = y)
    (hl : ∀ᶠ t in 𝓝 0, q (ψ t) = t) (hr : ∀ᶠ z in 𝓝 y, z ∈ S → ψ (q z) = z) :
    Injective (fderiv ℂ ψ 0) ∧ ∀ π : Vec n →L[ℂ] Vec k, Injective (π ∘ fderiv ℂ ψ 0) →
      ∃ W ∈ 𝓝 y, InjOn π (S ∩ W) := by
  have hq₀ : q y = 0 := h₀ ▸ hl.self_of_nhds
  have hf : q ∘ ψ =ᶠ[𝓝 0] id := hl
  have hi : Injective (fderiv ℂ (q ∘ ψ) 0) := by
    rw [hf.fderiv_eq, fderiv_id]
    exact injective_id
  rw [fderiv_comp _ (h₀.symm ▸ hq.differentiableAt) hψ.differentiableAt] at hi
  refine ⟨fun _ _ he => hi (congrArg (fderiv ℂ q (ψ 0)) he), fun π hπ => ?_⟩
  let D := π.comp (fderiv ℂ ψ 0)
  have hD : Injective D.toLinearMap := hπ
  let e := (LinearEquiv.ofBijective D.toLinearMap
    ⟨hD, LinearMap.injective_iff_surjective.mp hD⟩).toContinuousLinearEquiv
  have he : HasStrictFDerivAt (π ∘ ψ) e.toContinuousLinearMap 0 :=
    π.hasStrictFDerivAt.comp _ hψ.hasStrictFDerivAt
  let g := he.localInverse (π ∘ ψ) e 0
  have ht : Tendsto q (𝓝 y) (𝓝 0) := hq₀ ▸ hq.continuousAt.tendsto
  have hh : ∀ᶠ z in 𝓝 y, z ∈ S → ψ (g (π z)) = z := by
    filter_upwards [hr, ht.eventually he.eventually_left_inverse] with z hz he h
    change g (π (ψ (q z))) = q z at he
    rw [hz h] at he
    rw [he, hz h]
  exact ⟨_, hh, fun _ ha _ hb h => (ha.2 ha.1).symm.trans ((congrArg (ψ ∘ g) h).trans (hb.2 hb.1))⟩

theorem exists_tangent (h : RegularAt S y k) :
    ∃ L : Vec k →L[ℂ] Vec n, Injective L ∧ ∀ π : Vec n →L[ℂ] Vec k,
      Injective (π ∘ L) → ∃ W ∈ 𝓝 y, InjOn π (S ∩ W) := by
  obtain ⟨ψ, q, hψ, hq, h₀, hl, hr⟩ := h
  exact ⟨_, tangent_of_parametrization hψ hq h₀ (hl.mono fun _ h => h.2) hr⟩

end ComplexGerms.RegularAt
end ZilberPink
