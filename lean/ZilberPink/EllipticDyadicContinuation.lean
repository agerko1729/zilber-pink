import ZilberPink.ProjectiveBranchesReturn
import ZilberPink.EllipticMotionRow

/-! Projective row germs continued over the same path agree at the endpoint. -/

namespace ZilberPink.EllipticDyadic

open PathCover Set Function Filter
open scoped Topology
noncomputable section

open ProjectiveBranches Coordinates Fuchsian Infinitesimal EllipticMotion unitInterval
open scoped Matrix.Norms.Frobenius

structure Continuation (γ : I → ℂ) (f g : Row) where
  F : I → Row
  regular : ∀ s, AnalyticAt ℂ (F s) (γ s) ∧ F s (γ s) ≠ 0
  local_eq : ∀ s, ∀ᶠ t in 𝓝 s, Agrees (γ t) (F s) (F t)
  first : Agrees (γ 0) (F 0) f
  last : Agrees (γ 1) (F 1) g

theorem Continuation.unique {γ : I → ℂ} (hc : Continuous γ) {f g h : Row}
    (hf : ContinuousAt f (γ 0)) (hn : f (γ 0) ≠ 0)
    (A : Continuation γ f g) (B : Continuation γ f h) : Agrees (γ 1) g h := by
  let E := fun s => Agrees (γ s) (A.F s) (B.F s)
  obtain ⟨_,_,hb⟩ := exists_basis
  have he : IsLocallyConstant E := (IsLocallyConstant.iff_eventually_eq _).mpr fun s => by
    obtain ⟨C,_,hs₁,hC⟩ := hb (γ s) (A.F s) (A.regular s).1 (A.regular s).2
    obtain ⟨D,_,hs₂,hD⟩ := hb (γ s) (B.F s) (B.regular s).1 (B.regular s).2
    have hs : γ s ∈ C.U ∩ D.U := ⟨hs₁,hs₂⟩
    filter_upwards [hc.continuousAt.eventually ((C.open_U.inter D.open_U).eventually_mem hs),
      A.local_eq s,B.local_eq s] with t ht ha hb
    rw [←hC] at ha
    rw [←hD] at hb
    unfold E
    rw [←hC,←hD]
    apply propext
    constructor
    · intro e
      have h₁ := ha.trans e (A.regular t).1.continuousAt (A.regular t).2
      have h₂ := h₁.trans hb.symm (B.regular t).1.continuousAt (B.regular t).2
      exact Patch.agree_on h₂ ht hs
    intro e
    have h₁ := ha.symm.trans (Patch.agree_on e hs ht) (C.analytic _ ht.1).continuousAt (C.ne _ ht.1)
    exact h₁.trans hb (D.analytic _ ht.2).continuousAt (D.ne _ ht.2)
  have h₀ : E 0 := A.first.trans B.first.symm hf hn
  have h₁ := (he.apply_eq_of_preconnectedSpace 0 1) ▸ h₀
  exact (A.last.symm.trans h₁ (A.regular 1).1.continuousAt (A.regular 1).2).trans
    B.last (B.regular 1).1.continuousAt (B.regular 1).2

theorem continued_return {D : Set ℂ} {x : D} (γ : Path x x)
    {J : ℂ → ℂ} (ha : AnalyticOnNhd ℂ J D) (hd : ∀ z ∈ D, deriv J z ≠ 0)
    {A U : ℂ → Mat 2} (hA : AnalyticOnNhd ℂ A D)
    (hu : ∀ᶠ t in 𝓝 x.val, LinearAt A U t) (hdet : (U x.val).det ≠ 0)
    {f : Row} (hstart : Agrees x.val (row U) (f ∘ J)) :
    Nonempty (Continuation (fun t => J (γ t).val) f (turn f (returnMatrix A γ (U x.val)))) := by
  obtain ⟨F,hF,hcont,h₀,h₁⟩ := fundamental_branches γ hA hu hdet
  have hex (s : I) : ∃ g : Row, AnalyticAt ℂ g (J (γ s).val) ∧
      g (J (γ s).val) ≠ 0 ∧ g ∘ J =ᶠ[𝓝 (γ s).val] F s := by
    have h := ha _ (γ s).property
    have k := hd _ (γ s).property
    have hl := h.hasStrictDerivAt.eventually_left_inverse k
    have h₀ := hl.self_of_nhds
    exact ⟨_,(hF s).1.comp_of_eq (h.analyticAt_localInverse k) h₀,
      by simpa only [Function.comp_apply,h₀] using (hF s).2,hl.mono fun _ e => congrArg (F s) e⟩
  choose G hG hn he using hex
  refine ⟨⟨G,fun s => ⟨hG s,hn s⟩,?_,?_,?_⟩⟩
  · intro s
    have ht := (continuous_subtype_val.comp γ.continuous).tendsto s
    filter_upwards [hcont s,ht.eventually (eventually_eventually_nhds.mpr (he s))] with t h e
    have e' : G s ∘ J =ᶠ[𝓝 (γ t).val] F s := e
    exact (h.congr e'.symm (he t).symm).of_comp (ha _ (γ t).property) (hd _ (γ t).property)
  · have e := he 0
    simp only [γ.source] at e ⊢
    exact (hstart.congr (e.trans h₀).symm .rfl).of_comp (ha _ x.property) (hd _ x.property)
  have e := he 1
  simp only [γ.target] at e ⊢
  let M := returnMatrix A γ (U x.val)
  have h : Agrees x.val (row (fun t => U t * M)) (turn f M ∘ J) := hstart.mul_right M
  exact (h.congr (e.trans h₁).symm .rfl).of_comp (ha _ x.property) (hd _ x.property)

end
end ZilberPink.EllipticDyadic
