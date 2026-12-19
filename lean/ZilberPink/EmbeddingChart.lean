import ZilberPink.DomainRegular

/-!
# Coordinates for relative holomorphic germs on the quotient

A local embedding with the factorization property preserves
the regularity test for every subset at every class in its
region. No analytic equations for the subset are assumed.
-/

namespace ZilberPink.Coordinates.DomainQuotient

open ComplexGerms Set Filter
open scoped Topology Matrix.Norms.Elementwise

variable {r k d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {D : Set (polarizedFrames w a Q)}
    {A : Set (DomainQuotient Γ D)} {x y : DomainQuotient Γ D}

/-- A homeomorphism onto a subset of a finite coordinate
space on a neighborhood. At each nearby class, scalar
holomorphic functions come from ambient coordinate germs. -/
structure EmbeddingChart (x : DomainQuotient Γ D) (k : ℕ) where
  coord : DomainQuotient Γ D → Vec k
  recover : Vec k → DomainQuotient Γ D
  region : Set (DomainQuotient Γ D)
  isOpen : IsOpen region
  mem : x ∈ region
  continuous : ∀ y ∈ region, ContinuousAt coord y
  continuous_recover : ContinuousOn recover (coord '' region)
  left_inv : ∀ y ∈ region, recover (coord y) = y
  holomorphic : ∀ y ∈ region, Holomorphic univ y coord
  factors : ∀ y ∈ region, ∀ (A : Set (DomainQuotient Γ D)) (v : DomainQuotient Γ D → ℂ),
    Holomorphic A y v → ∃ f : Vec k → ℂ, AnalyticAt ℂ f (coord y) ∧
      ∀ᶠ z in 𝓝 y, z ∈ A → f (coord z) = v z

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {v : DomainQuotient Γ D → E}

theorem Holomorphic.mono {B : Set (DomainQuotient Γ D)} (hv : Holomorphic A y v) (h : B ⊆ A) :
    Holomorphic B y v := by
  obtain ⟨C, hc, f, hf, he⟩ := hv
  exact ⟨C, hc, f, hf, he.mono fun _ ht hb => ht (h hb)⟩

theorem Holomorphic.comp (hv : Holomorphic A y v) (hy : y ∈ A)
    {g : E → F} (hg : AnalyticAt ℂ g (v y)) : Holomorphic A y (g ∘ v) := by
  obtain ⟨C, rfl, f, hf, he⟩ := hv
  exact ⟨C, rfl, g ∘ f, hg.comp_of_eq hf (he.self_of_nhds hy),
    he.mono fun _ h hA => congrArg g (h hA)⟩

theorem Holomorphic.component {v : DomainQuotient Γ D → Vec k} (hv : Holomorphic A y v) (i : Fin k) :
    Holomorphic A y (fun z => v z i) := by
  obtain ⟨C, hc, f, hf, he⟩ := hv
  exact ⟨C, hc, fun t => f t i, analyticAt_pi_iff.mp hf i, he.mono fun _ h hA => congrFun (h hA) i⟩

namespace EmbeddingChart

variable (L : EmbeddingChart x k)

theorem injective : InjOn L.coord L.region :=
  fun _ hu _ hv he => (L.left_inv _ hu).symm.trans ((congrArg L.recover he).trans (L.left_inv _ hv))

theorem recover_spec {t : Vec k} (h : t ∈ L.coord '' (A ∩ L.region)) :
    L.recover t ∈ A ∧ L.coord (L.recover t) = t := by
  obtain ⟨z, ⟨hz, hm⟩, rfl⟩ := h
  rw [L.left_inv z hm]
  exact ⟨hz, rfl⟩

theorem regular_iff (hy : y ∈ L.region) (hyA : y ∈ A) (d : ℕ) :
    Regular A y d ↔ RegularAt (L.coord '' (A ∩ L.region)) (L.coord y) d := by
  let S := L.coord '' (A ∩ L.region)
  have ha : Holomorphic A y L.coord := (L.holomorphic y hy).mono (subset_univ _)
  have ht : Tendsto L.recover (𝓝[S] (L.coord y)) (𝓝 y) := by
    have h := L.continuous_recover (L.coord y) ⟨y, hy, rfl⟩
    change Tendsto _ _ _ at h
    rw [L.left_inv y hy] at h
    exact h.mono_left (nhdsWithin_mono _ (image_mono inter_subset_right))
  constructor
  · rintro ⟨v, u, hv, hu, _, hu₀, huv, hvu, hc⟩
    have hparam : AnalyticAt ℂ (L.coord ∘ u) 0 :=
      analyticAt_pi_iff.mpr fun i => hc _ (ha.component i)
    choose q hq hqe using fun i => L.factors y hy A _ (hv.component i)
    let F := fun t i => q i t
    have heq : ∀ᶠ t in 𝓝 y, t ∈ A → F (L.coord t) = v t :=
      (eventually_all.mpr hqe).mono fun _ he ht => funext fun i => he i ht
    have hut : Tendsto u (𝓝 0) (𝓝 y) := by rwa [← hu₀]
    refine ⟨L.coord ∘ u, F, hparam, analyticAt_pi_iff.mpr hq, congrArg L.coord hu₀, ?_, ?_⟩
    · filter_upwards [huv, hut.eventually (L.isOpen.mem_nhds hy), hut.eventually heq] with t hm hl heq
      exact ⟨⟨u t, ⟨hm.1, hl⟩, rfl⟩, (heq hm.1).trans hm.2⟩
    · apply eventually_nhdsWithin_iff.mp
      filter_upwards [self_mem_nhdsWithin, ht.eventually hvu, ht.eventually heq] with t hS hvu heq
      obtain ⟨hv, he⟩ := L.recover_spec hS
      rw [he] at heq
      exact (congrArg L.coord ((congrArg u (heq hv)).trans (hvu hv))).trans he
  · rintro ⟨ψ, q, hψ, hq, hψ₀, hu, hv⟩
    have hψt : Tendsto ψ (𝓝 0) (𝓝 (L.coord y)) := by simpa only [hψ₀] using hψ.continuousAt.tendsto
    have ht' := ht.comp (tendsto_nhdsWithin_iff.mpr ⟨hψt, hu.mono fun _ h => h.1⟩)
    have h₀ : (L.recover ∘ ψ) 0 = y := (congrArg L.recover hψ₀).trans (L.left_inv _ hy)
    refine ⟨q ∘ L.coord, L.recover ∘ ψ, ha.comp hyA hq, ?_, ?_, h₀, ?_, ?_, ?_⟩
    · change Tendsto _ _ _
      rwa [h₀]
    · exact (congrArg q hψ₀.symm).trans hu.self_of_nhds.2
    · filter_upwards [hu] with t h
      obtain ⟨hm, he⟩ := L.recover_spec h.1
      exact ⟨hm, (congrArg q he).trans h.2⟩
    · filter_upwards [L.isOpen.mem_nhds hy, (L.continuous _ hy).eventually hv] with z hz hv hm
      exact (congrArg L.recover (hv ⟨z, ⟨hm, hz⟩, rfl⟩)).trans (L.left_inv _ hz)
    · intro v hv
      obtain ⟨F, hF, he⟩ := L.factors y hy A v hv
      apply (hF.comp_of_eq hψ hψ₀).congr
      filter_upwards [hu, ht'.eventually he] with t ht he
      obtain ⟨hm, heq⟩ := L.recover_spec ht.1
      exact (congrArg F heq.symm).trans (he hm)

end EmbeddingChart
end ZilberPink.Coordinates.DomainQuotient
