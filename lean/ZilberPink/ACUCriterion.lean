import ZilberPink.ACUCover
import ZilberPink.ACUFills

/-!
# Exact end criterion for finite singular periods

For any finite period end cover in period rank at most one,
global finiteness of the singular set is equivalent to
individual regularity and pairwise agreement of the active
image germs near the escaping punctures.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set DomainQuotient PeriodEnds ProjectiveModel.CurveProjection
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)
    (hp : V.data.p (whole X) ≤ 1) (E : V.PeriodEndCover hs hΓ)

include hl hp

theorem regular_active_end {i : E.I} {t : ℂ} (ht : t ∈ halfDisk) (hv : Varies (E.q i) t) :
    let S := closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X))
    (∃ k, Regular S (E.q i t) k) →
      RegularImageGerm (E.q i t) (map (E.q i) (𝓝 t)) 1 ∧ map (E.q i) (𝓝 t) = 𝓝[S] (E.q i t) := by
  intro S ⟨k,hk⟩
  have h := E.family hl
  have hc := h.continuous i t ht
  have hm := h.lands i t ht
  have hdim : k = 1 := by
    have hreg := V.eventually_regular_domain hs hΓ hl isClosed_closure hk
    have hone := V.eventually_regular_period_le_one hs hΓ hl hp (E.q i t)
    obtain ⟨u,hu,hm,hr,ho⟩ := (hv.and_eventually (hm.and (hc.tendsto.eventually (hreg.and hone)))).exists
    obtain ⟨l,⟨L⟩⟩ := V.exists_domainEmbeddingChart hs hΓ hl (E.q i u)
    exact ((L.regular_iff L.mem hm k).mp (hr hm)).dim_eq ((L.regular_iff L.mem hm 1).mp (ho hm hu).2)
  subst k
  obtain ⟨l,⟨L⟩⟩ := V.exists_domainEmbeddingChart hs hΓ hl (E.q i t)
  have he := L.arc_fills hc (E.analytic_coord hl ht L) hm hv hk
  exact ⟨he.symm ▸ L.regularImageGerm hm.self_of_nhds hk,he⟩

theorem finite_singular_iff_compatible_ends :
    let S := closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X))
    {b ∈ S | ¬ ∃ k, Regular S b k}.Finite ↔ CompatibleEnds E.q := by
  intro S
  letI := V.t2Space_domain hs hΓ hl
  constructor
  · intro h
    let A := {b ∈ S | ¬ ∃ k, Regular S b k}
    let U := {t | ∀ i : E.I, Escapes (E.q i) → E.q i t ∉ A}
    have hU : U ∈ 𝓝[≠] (0 : ℂ) := by
      apply eventually_all.mpr
      intro i
      by_cases hi : Escapes (E.q i)
      · exact (hi.avoids h.isCompact).mono fun _ h _ => h
      exact .of_forall fun _ hn => (hi hn).elim
    have hr (i : E.I) (hi : Escapes (E.q i)) (t : ℂ) (ht : t ∈ halfDisk ∩ U) (hv : Varies (E.q i) t) :
        RegularImageGerm (E.q i t) (map (E.q i) (𝓝 t)) 1 ∧ map (E.q i) (𝓝 t) = 𝓝[S] (E.q i t) := by
      apply V.regular_active_end hs hΓ hl hp E ht.1 hv
      by_contra hn
      exact ht.2 i hi ⟨((E.family hl).lands i t ht.1).self_of_nhds,hn⟩
    refine ⟨U,hU,fun i hi t ht hv => (hr i hi t ht hv).1,fun i j hi hj t ht s hs' hv hv' he => ?_⟩
    rw [(hr i hi t ht hv).2,(hr j hj s hs' hv').2,he]
  intro he
  exact he.finite_singular (E.family hl) (fun b _ => V.exists_domainEmbeddingChart hs hΓ hl b)
    (fun b => (V.eventually_regular_period_le_one hs hΓ hl hp b).mono fun _ h hy hn => (h hy hn).2)

end ZilberPink.Coordinates.Variation
