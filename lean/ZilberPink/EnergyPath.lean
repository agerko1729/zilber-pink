import ZilberPink.EnergyPathDepth
import ZilberPink.EnergyPathDisks
import ZilberPink.EnergyPathLift
import ZilberPink.EnergyPathWords
import ZilberPink.YPTrace

/-!
# Lifting short words on a punctured plane

The alphabet is chosen on the based path cover. For
every covering and starting lift, the chain ends at
the monodromy image of the starting lift.
-/

namespace ZilberPink.PathCover

open Energy Energy.Hermitian Energy.Cut Set Metric

variable {P : Finset ℂ} {w : punctured P} {t : ℝ}
  (H : PuncturedLine (puncturedCover P w) P (point w) t)
  {S : Set (FundamentalGroup (punctured P) w)}
  (hS : Generators (puncturedCover P w) P (point w) (sizeScale P.card t) (gapScale P.card t) S)
  (v : List (FundamentalGroup (punctured P) w)) (hv : ∀ a ∈ v, a ∈ alphabet S)
  {Ω : Type*} [TopologicalSpace Ω] {π : Ω → punctured P} (hc : IsCoveringMap π) (u : π ⁻¹' {w})

noncomputable def wordCost (q n : ℕ) (t K : ℝ) : ℝ :=
  1200000 * (K+1) * q * n * (1+t+Real.log (q+1))

theorem wordCost_le (q n : ℕ) (t K : ℝ) (hK : 0 ≤ K) :
    wordCost q n t K ≤ 1200000 * (K+1) * q * n * (1+t+q) := by
  unfold wordCost
  gcongr
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < q+1 by positivity)]

include H hS hv in
theorem word_disks {K : ℝ} {ρ : ℂ → ℝ}
    (hK : 0 ≤ K) (hb : ∀ x ∉ P, 0 ≤ ρ x ∧ ρ x * infDist x P ≤ K) :
    ∃ (l : ℝ) (γ : ℝ → Ω) (D : PathDisks 0 l),
      γ 0 = u.val ∧ γ l = (hc.monodromy v.prod.toPath u).val ∧ ContinuousOn γ (Icc 0 l) ∧
      (∀ a ∈ Icc 0 l, (π (γ a)).val = (D.D a).center) ∧
      (∀ a ∈ Icc 0 l, (D.D a).region ⊆ core P (sizeScale P.card t) (gapScale P.card t)) ∧
      (∀ a ∈ Icc 0 l, ∀ x ∈ (D.D a).region, ρ x * (D.D a).radius ≤ Real.log 2 / 8) ∧
      D.cost l ≤ wordCost P.card v.length t K := by
  have h := (H.shortWalk hS v hv).map (w := fun x => (π x).val)
    (continuous_transport hc u (isOpen_punctured P)) (fun p => congrArg Subtype.val (transport_proj hc u p))
  have he : (puncturedCover P w).deck v.prod (point w) = deck v.prod (point w) := rfl
  rw [he,transport_point,transport_deck_point] at h
  have hr (p : ℂ) (hp : p ∈ P) : ‖p‖ ≤ sizeScale P.card t :=
    (H.size p (Finset.mem_insert_of_mem hp)).trans (le_add_of_nonneg_right (gapScale_pos _ _).le)
  obtain ⟨l,γ,D,h₀,h₁,hγ,hπ,hd,hs,hi⟩ := h.exists_disks (continuous_subtype_val.comp hc.continuous)
    H.nonempty hr (gapScale_pos _ _) hK hb
  exact ⟨l,γ,D,h₀,h₁,hγ,hπ,hd,hs,hi.trans_eq (by unfold wordCost; ring)⟩

include H hS hv in
theorem uniform_word_disks {K T : ℝ} {ψ : ℂ → ℝ} (hK : 0 ≤ K) (hT : 0 ≤ T)
    (hψ : ∀ z ∈ Cutoff.depthRegion P H.cuspScale.ε H.cuspScale.R T, ψ z = 1) :
    ∃ (l : ℝ) (γ : ℝ → Ω) (D : PathDisks 0 l),
      γ 0 = u.val ∧ γ l = (hc.monodromy v.prod.toPath u).val ∧ ContinuousOn γ (Icc 0 l) ∧
      (∀ a ∈ Icc 0 l, (π (γ a)).val = (D.D a).center) ∧
      (∀ a ∈ Icc 0 l, (D.D a).region ⊆ punctured P) ∧
      (∀ a ∈ Icc 0 l, ∀ x ∈ (D.D a).region, ψ x = 1) ∧
      (∀ a ∈ Icc 0 l, ∀ x ∈ (D.D a).region, K * H.cuspScale.uniformDensity x * (D.D a).radius ≤ Real.log 2 / 8) ∧
      D.cost l ≤ wordCost P.card v.length t K := by
  obtain ⟨l,γ,D,h₀,h₁,hγ,hπ,hd,hs,hi⟩ := word_disks H hS v hv hc u hK (H.cuspScale.uniformDensity_mul_distance hK)
  exact ⟨l,γ,D,h₀,h₁,hγ,hπ,fun a ha => (hd a ha).trans (core_avoids (gapScale_pos _ _)),
    fun a ha x hx => hψ x (H.core_subset_depthRegion hT (hd a ha hx)),hs,hi⟩

end ZilberPink.PathCover
