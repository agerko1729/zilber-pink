import ZilberPink.ADFRigidity
import ZilberPink.ADDFinite
import ZilberPink.ACPFiber

/-!
# Finiteness of singular periods in period rank at most one

Take the closure in the generic domain quotient at the
chosen rational level. No compactness, torsion-freeness
or arithmetic hypothesis on the base is required.
-/

namespace ZilberPink.Coordinates.Variation

open DomainQuotient Set Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    (V : Variation M d) (hs : M.Smooth) {x : X} {Γ : Subgroup (RationalChange d)}
    (hΓ : V.monodromyGroup x ≤ Γ) (hl : V.DomainLevel hs x Γ)

include hs hl

theorem stabilizerCount_of_escapes {R : ℝ} {f : ℂ → X} (hR : 0 < R)
    (hf : ∀ t ∈ Energy.Hermitian.finiteEnd 0 R, M.HolomorphicCurveAt f t)
    (he : PeriodEnds.Escapes (V.hodgePeriodMap hΓ hs ∘ M.point ∘ f)) :
    ∃ n, ∀ᶠ t in 𝓝[≠] (0:ℂ), V.periodStabilizerCount hΓ (f t) = n := by
  obtain ⟨P⟩ := V.exists_integralPresentation hs hΓ hl
  exact V.count_of_pair_rigidity hs hΓ hl P (LogPair.rigidity _ _) hR hf he

theorem regularImageGerm_of_escapes {R : ℝ} {f : ℂ → X} (hR : 0 < R)
    (hf : ∀ t ∈ Energy.Hermitian.finiteEnd 0 R, M.HolomorphicCurveAt f t)
    (he : PeriodEnds.Escapes (V.hodgePeriodMap hΓ hs ∘ M.point ∘ f)) :
    let q := V.hodgePeriodMap hΓ hs ∘ M.point ∘ f
    ∀ᶠ t in 𝓝[≠] (0:ℂ), RegularImageGerm (q t) (Filter.map q (𝓝 t)) 1 := by
  obtain ⟨n,hn⟩ := V.stabilizerCount_of_escapes hs hΓ hl hR hf he
  have hh := (eventually_nhdsWithin_iff.mp hn).eventually_nhds
  filter_upwards [V.eventually_regularImageGerm_of_escapes hs hΓ hl hR hf he,hn,
    hh.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t hr ht hne h₀
  apply hr
  filter_upwards [hne,eventually_ne_nhds h₀] with s hs h₀
  rw [ht,hs h₀]

variable (hp : V.data.p (whole X) ≤ 1)
include hp

theorem finite_singular_one :
    let S := closure (V.domainPeriodImage hΓ (V.hodgeDomain x) (whole X))
    {b ∈ S | ¬ ∃ k, Regular S b k}.Finite := by
  obtain ⟨P⟩ := V.exists_integralPresentation hs hΓ hl
  exact V.finite_singular_of_pair_rigidity hs hΓ hl P (LogPair.rigidity _ _) hp

theorem finite_hodgeSingular_one : (V.hodgeSingular hΓ).Finite :=
  (V.finite_singular_one hs hΓ hl hp).image _

theorem isClosed_hodgeSingular_preimage_one : IsClosed (V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ) := by
  let S := V.hodgeSingular hΓ
  have he : V.chosenPeriodMap hΓ ⁻¹' S = ⋃ b ∈ S, V.chosenPeriodMap hΓ ⁻¹' {b} := by
    ext y
    simp
  change IsClosed (V.chosenPeriodMap hΓ ⁻¹' S)
  rw [he]
  exact (V.finite_hodgeSingular_one hs hΓ hl hp).isClosed_biUnion fun b _ =>
    V.isClosed_domain_fiber_one hs hΓ hl hp b

theorem domainConclusion_iff_numerical_one :
    V.ChosenConclusion hΓ (V.hodgeSingular hΓ) ↔ FiniteLocus (V.chosenImageNumerical hΓ) :=
  V.chosenConclusion_iff_numerical_of_period_le_one hΓ hs hp
    (V.isClosed_hodgeSingular_preimage_one hs hΓ hl hp) (V.singular_proper_of_period_le_one hs hΓ hl hp)

end ZilberPink.Coordinates.Variation
