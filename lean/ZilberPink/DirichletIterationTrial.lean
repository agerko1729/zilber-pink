import ZilberPink.DirichletIterationBlend
import ZilberPink.DirichletIterationContinuous

/-!
# Finitely many competing metrics on the reference surface
-/

namespace ZilberPink.Energy.Dirichlet.Deformation

open Function Filter Set Matrix Cut Hermitian MeasureTheory Weighted
open scoped Topology
noncomputable section

variable {F Ω : Type} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {U W : Set ℂ} (B : Deformation U)
    {P : Finset ℂ} (hp : X.base = (P : Set ℂ)ᶜ) {L : FlatMetric X ρ}
    (hi : IntegrableOn L.baseDensity X.base) {e : ℂ → ℝ} {ε : ℝ}

include hp hi in
theorem moved_trial (t : ℂ) (hε : 0 < ε) :
    ∃ (A : FlatMetric X ρ) (K : Set ℂ), IsCompact K ∧ K ⊆ X.base ∧ AgreesOutside A L K ∧
      IntegrableOn A.baseDensity X.base ∧ B.movedTotal A t < 16*wholeEnergy (B.covers X t) ρ + ε := by
  obtain ⟨Q,hQ⟩ := B.punctures hp t
  obtain ⟨A,K,hK,hsub,hg,ha,he⟩ := exists_compact_trial hQ (B.integrable hi t) (lt_add_of_pos_right _ hε)
  let H := (B.marking X t).forward.pull A
  have h₁ : (B.e t).symm '' K ⊆ X.base := by
    rintro _ ⟨z,hz,rfl⟩
    exact (B.marking X t).backward.bij.mapsTo (hsub hz)
  have h₂ : AgreesOutside H L ((B.e t).symm '' K) := fun p hp' =>
    hg p (fun hx => hp' ⟨B.e t (X.z p),hx,(B.e t).symm_apply_apply _⟩)
  have h₃ := ((B.marking X t).forward.compare (B.forward_two t) A ha).1
  have h₄ := total_congr_value (B.reference H t) A rfl (B.covers X t).open_base.measurableSet Subset.rfl
  exact ⟨H,_,hK.image (B.e t).symm.continuous,h₁,h₂,h₃,h₄.trans_lt he⟩

include hp hi in
theorem finite_trials (hw : IsCompact W) (hu : W ⊆ U) (hne : W.Nonempty)
    (he : ContinuousOn e W) (heq : ∀ t ∈ W, e t = 16*wholeEnergy (B.covers X t) ρ) (hε : 0 < ε) :
    ∃ (I : Finset W) (_ : I.Nonempty) (H : ↥I → FlatMetric X ρ) (K : Set ℂ),
      IsCompact K ∧ K ⊆ X.base ∧ (∀ i, AgreesOutside (H i) L K) ∧
      (∀ i, IntegrableOn (H i).baseDensity X.base) ∧
      (∀ i, B.movedTotal (H i) i.val.val < e i.val.val + ε) ∧
      ∀ t ∈ W, ∃ i, B.movedTotal (H i) t < e t + ε := by
  classical
  choose A J hc hk ha hg h using fun t : W => B.moved_trial hp hi t hε
  have ht (t : W) : B.movedTotal (A t) t < e t + ε := by rw [heq t t.2]; exact h t
  let V := fun t : W => {s | s ∈ W → B.movedTotal (A t) s < e s + ε}
  have hv (t : W) : V t ∈ 𝓝 t.val := by
    apply eventually_nhdsWithin_iff.mp
    exact ((B.movedTotal_cont (hu t.2) _ (hg t)).continuousWithinAt).eventually_lt
      ((he t t.2).add continuousWithinAt_const) (ht t)
  obtain ⟨I,hI⟩ := hw.elim_nhds_subcover' (fun x hx => V ⟨x,hx⟩) (fun x hx => hv ⟨x,hx⟩)
  obtain ⟨x,hx⟩ := hne
  obtain ⟨j,hj,_⟩ := mem_iUnion₂.mp (hI hx)
  let K := ⋃ i ∈ I, J i
  have hK : IsCompact K := I.isCompact_biUnion fun i _ => hc i
  refine ⟨I,⟨j,hj⟩,fun i => A i.val,K,hK,iUnion₂_subset (fun i _ => hk i),?_,fun i => hg i.val,
    fun i => ht i.val,fun t ht' => ?_⟩
  · exact fun i => (ha i.val).mono (subset_iUnion₂_of_subset i.val i.property Subset.rfl)
  obtain ⟨i,hi',hi''⟩ := mem_iUnion₂.mp (hI ht')
  exact ⟨⟨i,hi'⟩,hi'' ht'⟩

end
end ZilberPink.Energy.Dirichlet.Deformation
