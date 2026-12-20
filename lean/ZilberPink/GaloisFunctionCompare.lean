import ZilberPink.GaloisFunctionTransfer

/-! Comparison of continuous characters through a common arithmetic map and a finite covering. -/

namespace ZilberPink.RiemannCover

open PathCover Set Function Filter
open scoped Topology
noncomputable section

namespace PlaneFunction

variable {P Q R : Finset ℂ} {F : PlaneFunction P R} {G : PlaneFunction Q R}
  {x : punctured P} {y : punctured Q} {z : punctured R}
  (hf : F.map x = z) (hg : G.map y = z) (h : IsCoveringMap G.map) (hu : (G.map ⁻¹' {z}).Finite)
  {K : Type} [TopologicalSpace K] [T2Space K] {χ : Completed x → K} {ψ : Completed y → K}

include h hu in
theorem lift_power (hχ : Continuous χ) (hψ : Continuous ψ)
    (he : ∀ a b, F.loopsTo hf a = G.loopsTo hg b → χ (Trace.eta _ a) = ψ (Trace.eta _ b)) :
    ∃ m : ℕ, 0 < m ∧ ∀ a, ∃ b, F.completedTo hf (a^m) = G.completedTo hg b ∧ χ (a^m) = ψ b := by
  let H := (G.loopsTo hg).range
  have hi : H.FiniteIndex := finite_index hg h hu
  let m := H.index.factorial
  refine ⟨m,Nat.factorial_pos _,fun a => ?_⟩
  let f := fun a => (F.completedTo hf (a^m),χ (a^m))
  let g := fun b => (G.completedTo hg b,ψ b)
  have hc : Continuous f :=
    ((Trace.completedMap_continuous _).prodMk hχ).comp (continuous_id.pow m)
  have hc' : Continuous g := (Trace.completedMap_continuous _).prodMk hψ
  have hl : f a ∈ range g := by
    refine closure_minimal ?_ ((isCompact_range hc').isClosed.preimage hc) (Trace.dense_eta _ a)
    rintro _ ⟨u,rfl⟩
    have hm : F.loopsTo hf u ^ m ∈ H :=
      Subgroup.pow_mem_of_index_ne_zero_of_dvd hi.index_ne_zero _ (fun _ hj hk => Nat.dvd_factorial hj hk)
    rw [←map_pow] at hm
    obtain ⟨v,hv⟩ := hm
    refine ⟨Trace.eta _ v,?_⟩
    simp only [f,g,← map_pow,completedTo,Trace.completedMap_eta,hv,he _ _ hv.symm]
  obtain ⟨b,hb⟩ := hl
  exact ⟨b,congrArg Prod.fst hb.symm,congrArg Prod.snd hb.symm⟩

include h hu in
theorem stable_power (hF : F.Algebraic) (hG : G.Algebraic)
    (hq : ∀ t ∈ Q, IsAlgebraic ℚ t) (hy : IsAlgebraic ℚ y.val)
    (hr : ∀ t ∈ R, IsAlgebraic ℚ t) (hz : IsAlgebraic ℚ z.val)
    (hχ : Continuous χ) (hψ : Continuous ψ) (hs : Stable ψ)
    (he : ∀ a b, F.loopsTo hf a = G.loopsTo hg b → χ (Trace.eta _ a) = ψ (Trace.eta _ b)) :
    ∃ m : ℕ, 0 < m ∧ Stable (fun a => χ (a^m)) := by
  obtain ⟨m,hm,hl⟩ := lift_power hf hg h hu hχ hψ he
  refine ⟨m,hm,?_⟩
  filter_upwards [F.eventually_fixed hF,G.eventually_fixed hG,eventually_in_baseAut hq hy,eventually_in_baseAut hr hz,hs]
    with u h₁ h₂ h₃ h₄ h₅ σ hσ a
  let τ : baseAut y := ⟨σ.val,h₃ _ hσ⟩
  let ι : baseAut z := ⟨σ.val,h₄ _ hσ⟩
  obtain ⟨b,hb,he⟩ := hl a
  obtain ⟨c,hc,he'⟩ := hl (profiniteAction x σ a)
  have hm : c = profiniteAction y τ b := by
    apply completedTo_injective hg h hu
    rw [←hc,←map_pow,F.naturalTo hf σ ι rfl (h₁ _ hσ),G.naturalTo hg τ ι rfl (h₂ _ hσ),hb]
  exact he'.trans ((congrArg ψ hm).trans ((h₅ τ hσ b).trans he.symm))

end PlaneFunction

end
end ZilberPink.RiemannCover
