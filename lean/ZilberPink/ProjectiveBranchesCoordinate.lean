import ZilberPink.ProjectiveBranchesCountable

/-! Branch countability is uniform over all local analytic coordinates, domains and based loops. -/

namespace ZilberPink.ProjectiveBranches

open Set Function Matrix Coordinates Filter unitInterval
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

private theorem exists_row {w : ℂ} {J : ℂ → ℂ} (ha : AnalyticAt ℂ J w) (hd : deriv J w ≠ 0)
    {f : Row} (hf : AnalyticAt ℂ f w) (hn : f w ≠ 0) :
    ∃ g : Row, AnalyticAt ℂ g (J w) ∧ g (J w) ≠ 0 ∧ g ∘ J =ᶠ[𝓝 w] f := by
  have hl := ha.hasStrictDerivAt.eventually_left_inverse hd
  have h₀ := hl.self_of_nhds
  exact ⟨_,hf.comp_of_eq (ha.analyticAt_localInverse hd) h₀,
    by simpa only [Function.comp_apply,h₀] using hn,hl.mono fun _ h => congrArg f h⟩

theorem Agrees.congr {w : ℂ} {f g f' g' : Row}
    (h : Agrees w f g) (hf : f =ᶠ[𝓝 w] f') (hg : g =ᶠ[𝓝 w] g') : Agrees w f' g' := by
  filter_upwards [h,hf,hg] with z h h₁ h₂
  rwa [←h₁,←h₂]

theorem countable_in_coordinates {u : ℂ} {f : Row} (hf : AnalyticAt ℂ f u) (hn : f u ≠ 0) :
    ∃ B : Set Row, B.Countable ∧ (∀ b ∈ B, AnalyticAt ℂ b u ∧ b u ≠ 0) ∧
      ∀ {D : Set ℂ} {x : D} (γ : Path x x) {J : ℂ → ℂ},
      AnalyticOnNhd ℂ J D → (∀ z ∈ D, deriv J z ≠ 0) → J x.val = u →
      ∀ (F : I → Row),
        (∀ s, AnalyticAt ℂ (F s) (γ s).val ∧ F s (γ s).val ≠ 0) →
        (∀ s, ∀ᶠ t in 𝓝 s, Agrees (γ t).val (F s) (F t)) →
        Agrees x.val (F 0) (f ∘ J) → ∃ b ∈ B, Agrees x.val (F 1) (b ∘ J) := by
  obtain ⟨B,hB,hg,hcount⟩ := countable_branches hf hn
  refine ⟨B,hB,hg,?_⟩
  intro D x γ J ha hd he F hF heq h₀
  choose G hG hn he' using fun s => exists_row (ha _ (γ s).property) (hd _ (γ s).property) (hF s).1 (hF s).2
  let δ : Path u u := ⟨⟨fun s => J (γ s).val,ha.continuousOn.comp_continuous
    (continuous_subtype_val.comp γ.continuous) (fun t => (γ t).property)⟩,by simp [he],by simp [he]⟩
  have hh (s : I) : ∀ᶠ t in 𝓝 s, Agrees (δ t) (G s) (G t) := by
    have ht := (continuous_subtype_val.comp γ.continuous).tendsto s
    filter_upwards [heq s,ht.eventually (eventually_eventually_nhds.mpr (he' s))] with t h e
    have e' : G s ∘ J =ᶠ[𝓝 (γ t).val] F s := e
    exact (h.congr e'.symm (he' t).symm).of_comp (ha _ (γ t).property) (hd _ (γ t).property)
  have hstart : Agrees u (G 0) f := by
    have e := he' 0
    rw [γ.source] at e
    rw [←he]
    exact (h₀.congr e.symm .rfl).of_comp (ha _ x.property) (hd _ x.property)
  obtain ⟨b,hb,h⟩ := hcount δ G (fun s => ⟨hG s,hn s⟩) hh hstart
  have e := he' 1
  rw [γ.target] at e
  rw [←he] at h
  exact ⟨b,hb,(h.comp (ha _ x.property).continuousAt).congr e .rfl⟩

end
end ZilberPink.ProjectiveBranches
