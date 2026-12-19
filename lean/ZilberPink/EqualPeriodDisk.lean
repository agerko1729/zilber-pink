import ZilberPink.EqualPeriodCorrespondence
import ZilberPink.ADDComparisons
import ZilberPink.ADFRigidity
import ZilberPink.DomainPullback

/-!
# Disk test for two periods

Two holomorphic curves landing in one base have equal periods
throughout a punctured neighborhood if they coincide arbitrarily
near the puncture. In the case of an escaping pair, use the uniform
comparison of markings on the two logarithmic disks.
-/

namespace ZilberPink.Coordinates

open Filter Set DomainQuotient PeriodEnds HodgeMinors Energy.Hermitian
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M d} {f g : ℂ → X} {x : X} {Γ : Subgroup (RationalChange d)}
    (hs : M.Smooth) (hΓ : V.monodromyGroup x ≤ Γ)

namespace LogPair

theorem Branch.eventually_eq (A : Branch V x f) (B : Branch V x g)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q x) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q x) v u)
    (hI : ∀ e ∈ Γ, e.integral)
    (he : ∃ᶠ t in 𝓝[≠] (0:ℂ), V.hodgePeriodMap hΓ hs (M.point (f t)) = V.hodgePeriodMap hΓ hs (M.point (g t))) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), V.hodgePeriodMap hΓ hs (M.point (f t)) = V.hodgePeriodMap hΓ hs (M.point (g t)) := by
  by_contra hn
  have h : Rigid A.D B.D := rigidity V x A.lift B.lift A.ne B.ne
  have hh : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ e ∈ markings A.D B.D (A.u t) (B.u t), e ∉ Γ := by
    apply h.uniform A.limits B.limits
    intro e c K hc he
    by_cases hm : e ∈ Γ
    · have hu := eventually_distinct hs hΓ A.lift B.lift A.loop B.loop hm hn A.pos hc he K
      filter_upwards [A.limits.eventually hu, B.limits.eventually self_mem_nhdsWithin] with t hu hn hm hb _
      have hd := hu _ hn hb (fun p => (columnSpace_mul ..).trans (hm.2.2 p))
      exact hd ((A.covers t).trans (B.covers t).symm)
    exact .of_forall fun _ _ _ => hm
  obtain ⟨t,he,ha,hb,hh⟩ := (he.and_eventually ((A.tracked hs hΓ).and ((B.tracked hs hΓ).and hh))).exists
  obtain ⟨C,hC,he₁⟩ := ha
  obtain ⟨D,hD,he₂⟩ := hb
  have heq := congrArg Subtype.val (he₁.trans (he.trans he₂.symm))
  obtain ⟨e,he,hf⟩ := (PolarizedQuotient.mk_eq_iff Γ C.val D.val).mp heq
  rw [hC,hD] at hf
  exact hh e ⟨hI e he,hQ e he,fun p => (hf p).symm⟩ he

end LogPair

namespace Variation

variable (V) (hl : V.DomainLevel hs x Γ) {R : ℝ} (hR : 0 < R)
    (hf : ∀ t ∈ finiteEnd 0 R, M.HolomorphicCurveAt f t)
    (hg : ∀ t ∈ finiteEnd 0 R, M.HolomorphicCurveAt g t)
    (he : ∃ᶠ t in 𝓝[≠] (0:ℂ), V.hodgePeriodMap hΓ hs (M.point (f t)) = V.hodgePeriodMap hΓ hs (M.point (g t)))

include hl hR hf hg he

private theorem equal_period_of_cluster (h : ¬ Escapes (V.hodgePeriodMap hΓ hs ∘ M.point ∘ f)) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), V.hodgePeriodMap hΓ hs (M.point (f t)) = V.hodgePeriodMap hΓ hs (M.point (g t)) := by
  let F := V.hodgePeriodMap hΓ hs ∘ M.point ∘ f
  let G := V.hodgePeriodMap hΓ hs ∘ M.point ∘ g
  obtain ⟨b,hb⟩ : ∃ b, MapClusterPt b (𝓝[≠] (0:ℂ)) F := by simpa only [Escapes,not_forall,not_not] using h
  let F' := Function.update F 0 b
  let G' := Function.update G 0 b
  have hh : ∀ᶠ t in 𝓝[≠] (0:ℂ), F' t = F t ∧ G' t = G t :=
    eventually_mem_nhdsWithin.mono fun _ hn => ⟨Function.update_of_ne hn ..,Function.update_of_ne hn ..⟩
  obtain ⟨hc,ha⟩ := V.hodgePeriod_extension_of_cluster hs hΓ hl hR hf hb
  have hF : Tendsto F' (𝓝[≠] 0) (𝓝 b) := by
    simpa only [Function.update_self] using hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0:ℂ) ≤ 𝓝 0)
  have hb' : MapClusterPt b (𝓝[≠] 0) G := by
    rw [mapClusterPt_iff_frequently]
    intro U hU
    exact (he.and_eventually ((hF.eventually hU).and hh)).mono fun t h =>
      (show F' t = G t from h.2.2.1.trans h.1) ▸ h.2.1
  obtain ⟨hc',ha'⟩ := V.hodgePeriod_extension_of_cluster hs hΓ hl hR hg hb'
  have hG : Tendsto G' (𝓝[≠] 0) (𝓝 b) := by
    simpa only [Function.update_self] using hc'.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0:ℂ) ≤ 𝓝 0)
  obtain ⟨k,⟨L⟩⟩ := V.exists_domainEmbeddingChart hs hΓ hl b
  have heq : ∃ᶠ t in 𝓝[≠] (0:ℂ), F' t = G' t :=
    (he.and_eventually hh).mono fun _ h => h.2.1.trans (h.1.trans h.2.2.symm)
  have he' (i : Fin k) : ∀ᶠ t in 𝓝[≠] (0:ℂ), L.coord (F' t) i = L.coord (G' t) i := by
    let q := fun u => L.coord u i
    have hq : Holomorphic univ b q := (L.holomorphic b L.mem).comp (mem_univ b) (analyticAt_pi_iff.mp analyticAt_id i)
    have h₁ := ha univ (.of_forall fun _ => mem_univ _) q hq
    have h₂ := ha' univ (.of_forall fun _ => mem_univ _) q hq
    have hz := (h₁.fun_sub h₂).eventually_eq_zero_or_eventually_ne_zero.resolve_right
      (heq.mono fun _ h => sub_eq_zero.mpr (congrArg q h))
    exact (hz.filter_mono nhdsWithin_le_nhds).mono fun _ h => sub_eq_zero.mp h
  filter_upwards [hF.eventually (L.isOpen.mem_nhds L.mem), hG.eventually (L.isOpen.mem_nhds L.mem),
    eventually_all.mpr he',hh] with t ht hu he hh
  exact hh.1.symm.trans ((L.injective ht hu (funext he)).trans hh.2)

theorem eventually_equal_period :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), V.hodgePeriodMap hΓ hs (M.point (f t)) = V.hodgePeriodMap hΓ hs (M.point (g t)) := by
  by_cases h₁ : Escapes (V.hodgePeriodMap hΓ hs ∘ M.point ∘ f)
  swap
  · exact V.equal_period_of_cluster hs hΓ hl hR hf hg he h₁
  by_cases h₂ : Escapes (V.hodgePeriodMap hΓ hs ∘ M.point ∘ g)
  swap
  · exact (V.equal_period_of_cluster hs hΓ hl hR hg hf (he.mono fun _ h => h.symm) h₂).mono fun _ h => h.symm
  obtain ⟨P⟩ := V.exists_integralPresentation hs hΓ hl
  obtain ⟨A⟩ := LogPair.exists_integral_branch hs hΓ hl P hR hf h₁
  obtain ⟨B⟩ := LogPair.exists_integral_branch hs hΓ hl P hR hg h₂
  let W := P.lattice.variation hs
  let hΓ' := P.lattice.monodromyGroup_le hs hΓ
  have he' (t) : W.hodgePeriodMap hΓ' hs (M.point (f t)) = W.hodgePeriodMap hΓ' hs (M.point (g t)) ↔
      V.hodgePeriodMap hΓ hs (M.point (f t)) = V.hodgePeriodMap hΓ hs (M.point (g t)) := by
    rw [← P.periodMap_eq hΓ,← P.periodMap_eq hΓ]
    exact P.identification.homeo.injective.eq_iff
  exact (A.eventually_eq hs hΓ' B P.isometry P.integral (he.mono fun t h => (he' t).mpr h)).mono fun t h => (he' t).mp h

end Variation
end ZilberPink.Coordinates
