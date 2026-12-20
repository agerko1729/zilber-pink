import ZilberPink.ProjectiveBranchesPatches

/-! The projective endpoints of all analytic continuations of one row germ form a countable family. -/

namespace ZilberPink.ProjectiveBranches

open Set Function Matrix Coordinates Filter unitInterval
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

private def Reached (S : Set Patch) (z : ℂ) (f : Row) : Prop :=
  ∃ H ∈ S, z ∈ H.U ∧ Agrees z f H.f

theorem countable_branches {u : ℂ} {f : Row} (hf : AnalyticAt ℂ f u) (hn : f u ≠ 0) :
    ∃ B : Set Row, B.Countable ∧ (∀ b ∈ B, AnalyticAt ℂ b u ∧ b u ≠ 0) ∧
      ∀ (γ : Path u u) (F : I → Row),
        (∀ s, AnalyticAt ℂ (F s) (γ s) ∧ F s (γ s) ≠ 0) →
        (∀ s, ∀ᶠ t in 𝓝 s, Agrees (γ t) (F s) (F t)) →
        Agrees u (F 0) f → ∃ b ∈ B, Agrees u (F 1) b := by
  obtain ⟨U,hU,hbasis⟩ := exists_basis
  obtain ⟨C,_,hu,hC⟩ := hbasis u f hf hn
  obtain ⟨S,hS,h₀,hext⟩ := C.countable_extensions hU
  let T := {A ∈ S | u ∈ A.U}
  refine ⟨Patch.f '' T,(hS.mono (fun _ h => h.1)).image _,?_,?_⟩
  · rintro _ ⟨A,⟨_,ha⟩,rfl⟩
    exact ⟨A.analytic u ha,A.ne u ha⟩
  intro γ F ha he hstart
  let E := fun s => Reached S (γ s) (F s)
  have move (A : Patch) (hA : A.U ∈ U) (s t : I) (hs : γ s ∈ A.U) (ht : γ t ∈ A.U)
      (h : Agrees (γ s) (F s) A.f) (h' : Agrees (γ t) (F t) A.f) (e : E s) : E t := by
    obtain ⟨D,hD,hd,hf⟩ := e
    have hh := hf.symm.trans h (ha s).1.continuousAt (ha s).2
    obtain ⟨H,hH,hu,hg⟩ := hext D hD A hA _ ⟨hd,hs⟩ hh
    exact ⟨H,hH,hu.symm ▸ ht,h'.trans (hg _ ht).symm (A.analytic _ ht).continuousAt (A.ne _ ht)⟩
  have hE : IsLocallyConstant E := (IsLocallyConstant.iff_eventually_eq _).mpr fun s => by
    obtain ⟨A,hA,hs,e⟩ := hbasis (γ s) (F s) (ha s).1 (ha s).2
    have h : Agrees (γ s) (F s) A.f := by rw [e]; exact Agrees.refl _ _
    filter_upwards [γ.continuous.continuousAt.eventually (A.open_U.eventually_mem hs),he s] with t ht hst
    have h' : Agrees (γ t) (F t) A.f := by rw [e]; exact hst.symm
    exact propext ⟨move A hA t s ht hs h' h,move A hA s t hs ht h h'⟩
  have hinit : E 0 := by
    unfold E
    rw [γ.source]
    exact ⟨C,h₀,hu,hC.symm ▸ hstart⟩
  have hlast := (hE.apply_eq_of_preconnectedSpace 0 1) ▸ hinit
  unfold E at hlast
  rw [γ.target] at hlast
  obtain ⟨A,hA,ha,he⟩ := hlast
  exact ⟨A.f,⟨A,⟨hA,ha⟩,rfl⟩,he⟩

end
end ZilberPink.ProjectiveBranches
