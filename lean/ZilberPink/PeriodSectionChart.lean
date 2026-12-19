import ZilberPink.PeriodFunctions
import ZilberPink.AnalyticFunctionChart

/-!
# Smooth period coordinates identify nearby section germs
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open TopologicalSpace CategoryTheory Opposite

namespace DomainQuotient

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {Γ : Subgroup (RationalChange r)} {D : Set (polarizedFrames w a Q)}
  {A : Set (DomainQuotient Γ D)} {x : A} {d k : ℕ}

variable (h : ∀ y : A, ∃ k, Nonempty (EmbeddingChart y.1 k))

theorem regular_sections (hr : Regular A x.1 k) : (functions A h).Regular x k := by
  classical
  obtain ⟨d,⟨L⟩⟩ := h x
  let a : A → Vec d := L.coord ∘ Subtype.val
  let S := L.coord '' (A ∩ L.region)
  have ha : ∀ᶠ y in 𝓝 x, ContinuousAt a y ∧
      ∀ v, (functions A h).test y v ↔ FactorsAt (B := TopCat.of A) a y v := by
    filter_upwards [(continuous_subtype_val.tendsto x).eventually (L.isOpen.mem_nhds L.mem)] with y hy
    exact ⟨(L.continuous _ hy).comp continuous_subtype_val.continuousAt,L.relative_iff hy⟩
  obtain ⟨ψ,q,hψ,hq,he,hu,hv⟩ := (L.regular_iff L.mem x.2 k).mp hr
  let g : Vec k → A := fun t => if h : ψ t ∈ S then ⟨L.recover (ψ t),(L.recover_spec h).1⟩ else x
  have hm (t) (ht : ψ t ∈ S) : (g t).1 = L.recover (ψ t) := by simp only [g,dif_pos ht]
  have hw₀ : g 0 = x := Subtype.ext ((hm _ hu.self_of_nhds.1).trans ((congrArg L.recover he).trans (L.left_inv _ L.mem)))
  apply (functions A h).regular_of_coordinates ha hq hw₀
  · filter_upwards [hψ.eventually_analyticAt,eventually_eventually_nhds.mpr hu] with t ht hb
    have hs : ∀ᶠ u in 𝓝 t, ψ u ∈ S := hb.mono fun _ hh => hh.1
    have hi : ψ t ∈ S := hs.self_of_nhds
    have hj : S ⊆ L.coord '' L.region := image_mono inter_subset_right
    have hp := (L.continuous_recover _ (hj hi)).mono hj
    change Tendsto _ _ _ at hp
    have hy : ContinuousAt g t := by
      apply tendsto_subtype_rng.mpr
      rw [hm _ hi]
      exact (hp.comp (tendsto_nhdsWithin_iff.mpr ⟨ht.continuousAt,hs⟩)).congr'
        (hs.mono fun u hh => (hm u hh).symm)
    have hd : ψ =ᶠ[𝓝 t] a ∘ g := hs.mono fun u hh =>
      ((L.recover_spec hh).2.symm.trans (congrArg L.coord (hm u hh).symm))
    exact ⟨hy,ht.congr hd,(congrArg q hd.self_of_nhds.symm).trans hb.self_of_nhds.2⟩
  filter_upwards [(continuous_subtype_val.tendsto x).eventually (L.isOpen.mem_nhds L.mem),
    ha.self_of_nhds.1.eventually hv] with y hy hh
  have ht : a y ∈ S := ⟨y.1,⟨y.2,hy⟩,rfl⟩
  have hs : ψ (q (a y)) = a y := hh ht
  exact Subtype.ext ((hm _ (hs.symm ▸ ht)).trans ((congrArg L.recover hs).trans (L.left_inv _ hy)))

end DomainQuotient
end
end ZilberPink.Coordinates
