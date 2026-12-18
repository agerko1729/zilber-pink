import ZilberPink.QuotientRegularDefs

/-!
# Comparing a polarized quotient germ with a coordinate germ

The identification is local on the subsets, with the topology
induced from each ambient space. It identifies scalar functions
tested on frames with restrictions of holomorphic functions in
the model coordinates. Neither germ is required to be regular.
-/

namespace ZilberPink.Coordinates.PolarizedQuotient

open ComplexGerms Filter Set
open scoped Topology Matrix.Norms.Elementwise

variable {r k m : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {Γ : Subgroup (RationalChange r)}

/-- A coordinate presentation of the subset germ, including its
relative holomorphic functions. All comparisons are near the given
points. The definition only concerns pointwise functions. -/
def ModelGerm (A : Set (PolarizedQuotient w a Q Γ)) (x : PolarizedQuotient w a Q Γ)
    (S : Set (Vec m)) (y : Vec m) : Prop :=
  x ∈ A ∧ y ∈ S ∧ ∃ (f : PolarizedQuotient w a Q Γ → Vec m) (g : Vec m → PolarizedQuotient w a Q Γ),
    ContinuousWithinAt f A x ∧ ContinuousWithinAt g S y ∧ f x = y ∧ g y = x ∧
    (∀ᶠ u in 𝓝 x, u ∈ A → f u ∈ S ∧ g (f u) = u) ∧
    (∀ᶠ t in 𝓝 y, t ∈ S → g t ∈ A ∧ f (g t) = t) ∧
    ∀ v : PolarizedQuotient w a Q Γ → ℂ, FrameHolomorphic A x v ↔
      ∃ F : Vec m → ℂ, AnalyticAt ℂ F y ∧ ∀ᶠ u in 𝓝 x, u ∈ A → F (f u) = v u

variable {A : Set (PolarizedQuotient w a Q Γ)} {x : PolarizedQuotient w a Q Γ}
  {S : Set (Vec m)} {y : Vec m}

theorem frameHolomorphic_pi_iff
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
    {v : PolarizedQuotient w a Q Γ → Vec k} :
    FrameHolomorphic A x v ↔ ∀ i, FrameHolomorphic A x (fun t => v t i) := by
  obtain ⟨C, rfl⟩ := Quotient.exists_rep x
  change FrameHolomorphic A (mk Γ C) v ↔ ∀ i, FrameHolomorphic A (mk Γ C) (fun t => v t i)
  simp_rw [frameHolomorphic_iff hQ C]
  constructor
  · rintro ⟨F, hF, he⟩ i
    exact ⟨fun t => F t i, analyticAt_pi_iff.mp hF i, he.mono fun _ h hm => congrFun (h hm) i⟩
  · intro h
    choose F hF he using h
    exact ⟨fun t i => F i t, analyticAt_pi_iff.mpr hF,
      (eventually_all.mpr he).mono fun _ he hm => funext fun i => he i hm⟩

/-- Regularity of the subset in the quotient can be read in
any supplied coordinate presentation. No freeness is needed. -/
theorem ModelGerm.regular_iff (h : ModelGerm A x S y)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u) (k : ℕ) :
    RegularQuotient A x k ↔ RegularAt S y k := by
  obtain ⟨hx, hy, f, g, hf, hg, hf₀, hg₀, hl, hr, he⟩ := h
  have ha : FrameHolomorphic A x f := by
    apply (frameHolomorphic_pi_iff hQ).mpr
    intro i
    apply (he _).mpr
    have hi : AnalyticAt ℂ (fun u : Vec m => u) y := analyticAt_id
    exact ⟨fun t => t i, analyticAt_pi_iff.mp hi i, .of_forall fun _ _ => rfl⟩
  have hft : Tendsto f (𝓝[A] x) (𝓝 y) := by rwa [← hf₀]
  have hgt : Tendsto g (𝓝[S] y) (𝓝 x) := by rwa [← hg₀]
  constructor
  · rintro ⟨v, u, hv, hu, hv₀, hu₀, huv, hvu, hc⟩
    have hparam : AnalyticAt ℂ (f ∘ u) 0 :=
      analyticAt_pi_iff.mpr fun i => hc _ ((frameHolomorphic_pi_iff hQ).mp ha i)
    choose q hq hqe using fun i => (he _).mp ((frameHolomorphic_pi_iff hQ).mp hv i)
    let F := fun t i => q i t
    have heq : ∀ᶠ t in 𝓝 x, t ∈ A → F (f t) = v t :=
      (eventually_all.mpr hqe).mono fun _ he ht => funext fun i => he i ht
    have hut : Tendsto u (𝓝 0) (𝓝 x) := by rwa [← hu₀]
    refine ⟨f ∘ u, F, hparam, analyticAt_pi_iff.mpr hq, (congrArg f hu₀).trans hf₀, ?_, ?_⟩
    · filter_upwards [huv, hut.eventually hl, hut.eventually heq] with t hm hl heq
      exact ⟨(hl hm.1).1, (heq hm.1).trans hm.2⟩
    · apply eventually_nhdsWithin_iff.mp
      filter_upwards [eventually_nhdsWithin_iff.mpr hr, hgt.eventually hvu,
        hgt.eventually heq] with t hr hvu heq
      have he' := heq hr.1
      rw [hr.2] at he'
      simp only [Function.comp_apply, he', hvu hr.1, hr.2]
  · rintro ⟨ψ, q, hψ, hq, hψ₀, hu, hv⟩
    have hψt : Tendsto ψ (𝓝 0) (𝓝 y) := by simpa only [hψ₀] using hψ.continuousAt.tendsto
    have ht : Tendsto ψ (𝓝 0) (𝓝[S] y) :=
      tendsto_nhdsWithin_iff.mpr ⟨hψt, hu.mono fun _ h => h.1⟩
    have hgψ : (g ∘ ψ) 0 = x := (congrArg g hψ₀).trans hg₀
    have hc : ContinuousAt (g ∘ ψ) 0 := by
      change Tendsto _ _ _
      rw [hgψ]
      exact hgt.comp ht
    refine ⟨q ∘ f, g ∘ ψ, ha.comp hx (by rwa [hf₀]), hc, ?_, hgψ, ?_, ?_, ?_⟩
    · simp only [Function.comp_apply, hf₀, ← hψ₀, hu.self_of_nhds.2]
    · filter_upwards [hu, hψt.eventually hr] with t hu hr
      exact ⟨(hr hu.1).1, (congrArg q (hr hu.1).2).trans hu.2⟩
    · apply eventually_nhdsWithin_iff.mp
      filter_upwards [eventually_nhdsWithin_iff.mpr hl, hft.eventually hv] with t hl hv
      exact (congrArg g (hv hl.1)).trans hl.2
    · intro v hv
      obtain ⟨F, hF, hFe⟩ := (he _).mp hv
      apply (hF.comp_of_eq hψ hψ₀).congr
      filter_upwards [hu, hψt.eventually hr, (hgt.comp ht).eventually hFe] with t hu hr hFe
      exact (congrArg F (hr hu.1).2.symm).trans (hFe (hr hu.1).1)

end ZilberPink.Coordinates.PolarizedQuotient
