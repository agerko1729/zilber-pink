import ZilberPink.DomainQuotient
import ZilberPink.QuotientExtension

/-!
# Regularity on the domain quotient

Relative regularity of a subset of a locally saturated domain
quotient agrees with regularity in the ambient polarized quotient.
For a closed region the two closure tests also agree.
-/

namespace ZilberPink.Coordinates.DomainQuotient

open Filter Set
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {D : Set (polarizedFrames w a Q)}

/-- Local holomorphic coordinates and an inverse pulling all
relatively holomorphic scalar germs back to holomorphic germs. -/
def Regular (A : Set (DomainQuotient Γ D)) (x : DomainQuotient Γ D) (k : ℕ) : Prop :=
  ∃ (f : DomainQuotient Γ D → Vec k) (g : Vec k → DomainQuotient Γ D),
    Holomorphic A x f ∧ ContinuousAt g 0 ∧ f x = 0 ∧ g 0 = x ∧
    (∀ᶠ t in 𝓝 0, g t ∈ A ∧ f (g t) = t) ∧
    (∀ᶠ y in 𝓝 x, y ∈ A → g (f y) = y) ∧
    ∀ v : DomainQuotient Γ D → ℂ, Holomorphic A x v → AnalyticAt ℂ (v ∘ g) 0

variable (x : DomainQuotient Γ D)

private noncomputable def retract (y : PolarizedQuotient w a Q Γ) : DomainQuotient Γ D := by
  classical
  exact if h : y ∈ PolarizedQuotient.mk Γ '' D then ⟨y, h⟩ else x

@[simp] private theorem retract_val (y : DomainQuotient Γ D) : retract x y.val = y := by
  unfold retract
  rw [dif_pos y.property]

variable (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
    (hD : LocallySaturated Γ D) (A : Set (DomainQuotient Γ D))

include hQ hD in
private theorem extend_holomorphic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : DomainQuotient Γ D → E} (h : Holomorphic A x f) :
    PolarizedQuotient.FrameHolomorphic (Subtype.val '' A) x.val (f ∘ retract x) := by
  rw [← holomorphic_iff hQ hD]
  simpa only [Function.comp_def, retract_val] using h

include hQ hD in
/-- A relative germ on the domain can be tested at any chosen lift. -/
theorem holomorphic_at_project {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (C : D) (v : DomainQuotient Γ D → E) :
    Holomorphic A (project C) v ↔ ∃ F : Mat r → E, AnalyticAt ℂ F C.val.val ∧
      ∀ᶠ B in 𝓝 C, project B ∈ A → F B.val.val = v (project B) := by
  constructor
  · intro h
    have hv := extend_holomorphic (project C) hQ hD A h
    obtain ⟨f, hf, he⟩ := (PolarizedQuotient.frameHolomorphic_iff hQ C.val).mp hv
    refine ⟨f, hf, ?_⟩
    filter_upwards [(continuous_subtype_val.tendsto C).eventually he] with B hb hB
    exact (hb ⟨project B, hB, rfl⟩).trans (congrArg v (retract_val (project C) (project B)))
  · exact fun h => ⟨C, rfl, h⟩

include hQ hD in
/-- Relative holomorphicity agrees with extension to the domain
quotient. Integrality is used for finite stabilizer averaging. -/
theorem holomorphic_iff_extension (hI : ∀ e ∈ Γ, e.integral)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (v : DomainQuotient Γ D → E) :
    Holomorphic A x v ↔ ∃ g, Holomorphic univ x g ∧ ∀ᶠ y in 𝓝 x, y ∈ A → g y = v y := by
  constructor
  · intro h
    obtain ⟨g, ⟨C, hc, F, hf, hF⟩, he⟩ :=
      (extend_holomorphic x hQ hD A h).exists_extension hQ hI
    refine ⟨g ∘ Subtype.val, (holomorphic_iff hQ hD g).mpr
      ⟨C, hc, F, hf, hF.mono fun _ h _ => h (mem_univ _)⟩, ?_⟩
    filter_upwards [(continuous_subtype_val.tendsto x).eventually he] with y hy hA
    exact (hy ⟨y, hA, rfl⟩).trans (congrArg v (retract_val x y))
  · rintro ⟨g, ⟨C, rfl, F, hf, he⟩, hg⟩
    refine ⟨C, rfl, F, hf, ?_⟩
    filter_upwards [he, ((isOpenQuotientMap hQ hD).continuous.tendsto C).eventually hg] with B he hg hA
    exact (he (mem_univ _)).trans (hg hA)

include hQ hD in
theorem regular_iff (k : ℕ) :
    Regular A x k ↔ PolarizedQuotient.RegularQuotient (Subtype.val '' A) x.val k := by
  constructor
  · rintro ⟨f, g, hf, hg, hf₀, hg₀, hright, hleft, htest⟩
    refine ⟨f ∘ retract x, Subtype.val ∘ g, extend_holomorphic x hQ hD A hf,
      continuous_subtype_val.continuousAt.comp hg, ?_, congrArg Subtype.val hg₀, ?_, ?_, ?_⟩
    · simpa using hf₀
    · filter_upwards [hright] with t ht
      exact ⟨⟨g t, ht.1, rfl⟩, by simpa using ht.2⟩
    · rw [nhds_subtype] at hleft
      obtain ⟨U, hU, hu⟩ := mem_comap.mp hleft
      filter_upwards [hU] with y hy hA
      obtain ⟨z, hz, rfl⟩ := hA
      simpa using congrArg Subtype.val (hu (a := z) hy hz)
    · exact fun v hv => htest (v ∘ Subtype.val) ((holomorphic_iff hQ hD v).mpr hv)
  · rintro ⟨f, g, hf, hg, hf₀, hg₀, hright, hleft, htest⟩
    have h₀ : (retract x ∘ g) 0 = x := by simp [hg₀]
    have he : (Subtype.val ∘ (retract x ∘ g)) =ᶠ[𝓝 0] g := by
      filter_upwards [hright] with t ht
      obtain ⟨y, _, hy⟩ := ht.1
      simp only [Function.comp_apply, ← hy, retract_val]
    have hc : ContinuousAt (retract x ∘ g) 0 := by
      apply tendsto_subtype_rng.mpr
      rw [h₀, ← hg₀]
      exact hg.tendsto.congr' he.symm
    refine ⟨f ∘ Subtype.val, retract x ∘ g, (holomorphic_iff hQ hD f).mpr hf, hc,
      hf₀, h₀, ?_, ?_, fun v hv => htest (v ∘ retract x) (extend_holomorphic x hQ hD A hv)⟩
    · filter_upwards [hright] with t ht
      obtain ⟨y, hy, heq⟩ := ht.1
      simp only [Function.comp_apply, ← heq, retract_val]
      exact ⟨hy, heq.symm ▸ ht.2⟩
    · filter_upwards [(continuous_subtype_val.tendsto x).eventually hleft] with y hy hA
      simp only [Function.comp_apply, hy ⟨y, hA, rfl⟩, retract_val]

theorem image_closure (h : IsClosed (PolarizedQuotient.mk Γ '' D)) :
    Subtype.val '' closure A = closure (Subtype.val '' A) :=
  Subset.antisymm (image_closure_subset_closure_image continuous_subtype_val)
    (closure_minimal (image_mono subset_closure) (h.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_closure))

include hQ hD in
theorem regular_closure_iff (h : IsClosed (PolarizedQuotient.mk Γ '' D)) (k : ℕ) :
    Regular (closure A) x k ↔ PolarizedQuotient.RegularQuotient (closure (Subtype.val '' A)) x.val k := by
  rw [regular_iff x hQ hD, image_closure A h]

end ZilberPink.Coordinates.DomainQuotient
