import ZilberPink.PolarizedTransitions

/-!
# Relative holomorphic coordinates on a polarized quotient

A function on a subset germ is tested by pulling it back to
polarized frames. The pullback must extend holomorphically in
ambient matrix coordinates. Regularity uses local coordinates
that identify this function class with holomorphic germs in
parameter space, also when a frame has nontrivial stabilizers.
-/

namespace ZilberPink.Coordinates.PolarizedQuotient

open Filter Set
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {Γ : Subgroup (RationalChange r)}

/-- Relative holomorphicity is tested only on frames representing
classes of the given subset near a representative of the point. -/
def FrameHolomorphic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : Set (PolarizedQuotient w a Q Γ)) (x : PolarizedQuotient w a Q Γ)
    (f : PolarizedQuotient w a Q Γ → E) : Prop :=
  ∃ C : polarizedFrames w a Q, mk Γ C = x ∧ ∃ F : Mat r → E, AnalyticAt ℂ F C.val ∧
    ∀ᶠ B in 𝓝 C, mk Γ B ∈ A → F B.val = f (mk Γ B)

/-- The inverse parametrization of the entire subset germ is
continuous at zero and pulls all relatively holomorphic scalar
functions back to holomorphic germs. -/
def RegularQuotient (A : Set (PolarizedQuotient w a Q Γ)) (x : PolarizedQuotient w a Q Γ)
    (k : ℕ) : Prop :=
  ∃ (f : PolarizedQuotient w a Q Γ → Vec k) (g : Vec k → PolarizedQuotient w a Q Γ),
    FrameHolomorphic A x f ∧ ContinuousAt g 0 ∧ f x = 0 ∧ g 0 = x ∧
    (∀ᶠ t in 𝓝 0, g t ∈ A ∧ f (g t) = t) ∧
    (∀ᶠ y in 𝓝 x, y ∈ A → g (f y) = y) ∧
    ∀ v : PolarizedQuotient w a Q Γ → ℂ, FrameHolomorphic A x v → AnalyticAt ℂ (v ∘ g) 0

variable {A : Set (PolarizedQuotient w a Q Γ)} {x : PolarizedQuotient w a Q Γ}
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {v : PolarizedQuotient w a Q Γ → E}
  (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)

include hQ in
/-- For a group of isometries one may use any representative. -/
theorem frameHolomorphic_iff (C : polarizedFrames w a Q) :
    FrameHolomorphic A (mk Γ C) v ↔ ∃ f : Mat r → E, AnalyticAt ℂ f C.val ∧
      ∀ᶠ B in 𝓝 C, mk Γ B ∈ A → f B.val = v (mk Γ B) := by
  refine ⟨?_, fun h => ⟨C, rfl, h⟩⟩
  rintro ⟨D, he, f, hf, hh⟩
  obtain ⟨L, hc, hl⟩ := exists_linear_move hQ he.symm
  refine ⟨f ∘ L, hf.comp_of_eq (L.analyticAt _) hc, ?_⟩
  rw [nhds_subtype] at hh
  obtain ⟨U, hU, hu⟩ := mem_comap.mp hh
  have ht : Tendsto (fun B : polarizedFrames w a Q => L B.val) (𝓝 C) (𝓝 D.val) := by
    rw [← hc]
    exact (L.continuous.comp continuous_subtype_val).tendsto C
  filter_upwards [ht.eventually hU] with B hB hA
  obtain ⟨T, ht, he⟩ := hl B
  have hv := hu (a := T) (show T.val ∈ U by rwa [ht]) (he.symm ▸ hA)
  simpa only [ht, he, Function.comp_apply] using hv

theorem FrameHolomorphic.comp (hv : FrameHolomorphic A x v) (hx : x ∈ A)
    {g : E → F} (hg : AnalyticAt ℂ g (v x)) : FrameHolomorphic A x (g ∘ v) := by
  obtain ⟨C, rfl, f, hf, he⟩ := hv
  exact ⟨C, rfl, g ∘ f, hg.comp_of_eq hf (he.self_of_nhds hx),
    he.mono fun _ h hA => congrArg g (h hA)⟩

include hQ in
theorem FrameHolomorphic.continuousWithinAt (hv : FrameHolomorphic A x v) (hx : x ∈ A) :
    ContinuousWithinAt v A x := by
  obtain ⟨C, rfl, f, hf, he⟩ := hv
  intro U hU
  have ht : ∀ᶠ B : polarizedFrames w a Q in 𝓝 C, f B.val ∈ U := by
    apply (hf.continuousAt.tendsto.comp (continuous_subtype_val.tendsto C)).eventually
    rwa [he.self_of_nhds hx]
  have hm := (isOpenQuotientMap (w := w) (a := a) Γ hQ).isOpenMap.image_mem_nhds (he.and ht)
  change ∀ᶠ y in 𝓝[A] (mk Γ C), v y ∈ U
  filter_upwards [mem_nhdsWithin_of_mem_nhds hm, self_mem_nhdsWithin] with y hy hyA
  obtain ⟨B, hb, rfl⟩ := hy
  exact (hb.1 hyA) ▸ hb.2

end ZilberPink.Coordinates.PolarizedQuotient
