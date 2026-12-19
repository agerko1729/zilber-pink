import ZilberPink.ACIShift
import ZilberPink.ACIRun
import ZilberPink.ACBPeriod

/-!
# Escape at a puncture of infinite monodromy

A single cluster value in the quotient forces
peripheral monodromy of finite order. At rational
domain level the period map therefore either
extends holomorphically or leaves every compact set.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set DiskMetric DomainQuotient Energy.Hermitian Energy.Hermitian.EndCover
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    (V : Variation M d) (hs : M.Smooth) {x : X} {Γ : Subgroup (RationalChange d)}
    (hΓ : V.monodromyGroup x ≤ Γ) (hl : V.DomainLevel hs x Γ) {p : ℂ} {r R : ℝ} {f : ℂ → X}

theorem finiteOrder_of_cluster_polarizedPeriod
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q x) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q x) v u)
    (hI : ∀ e ∈ Γ, e.integral)
    (hf : ∀ t ∈ finiteEnd p R, M.HolomorphicCurveAt f t) (hr : 0 < r) (hr' : r < R)
    {b : PolarizedQuotient V.weight V.label (V.Q x) Γ}
    (hb : MapClusterPt b (𝓝[≠] p) (V.polarizedPeriodMap hΓ ∘ M.point ∘ f)) :
    IsOfFinOrder (V.transportChange (ProjectiveModel.holomorphicTurn hf hr hr')) := by
  letI := M.pathConnected_points
  let γ := PathConnectedSpace.somePath (M.point (f (around p r 0))) (M.point x)
  obtain ⟨N,hN⟩ := finite_order_near hQ hI b (5/4)
  obtain ⟨t,ht,H,hH,he,hm⟩ := ((mapClusterPt_iff_frequently.mp hb _ hN).and_eventually
    (V.eventually_metric_run hΓ hf hr hr' γ N)).exists
  let δ := (γ.symm.trans (ProjectiveModel.holomorphicTurn hf hr hr')).trans γ
  have hh : IsOfFinOrder (V.transportChange δ) := ht _ (hΓ ⟨δ,rfl⟩) H hH he hm
  simp only [δ,transportChange_trans_mul,transportChange_symm,← mul_assoc] at hh
  exact isOfFinOrder_of_conjugate _ _ hh

include hl in
theorem finiteOrder_of_cluster_hodgePeriod
    (hf : ∀ t ∈ finiteEnd p R, M.HolomorphicCurveAt f t) (hr : 0 < r) (hr' : r < R)
    {b : DomainQuotient Γ (V.hodgeDomain x)}
    (hb : MapClusterPt b (𝓝[≠] p) (V.hodgePeriodMap hΓ hs ∘ M.point ∘ f)) :
    IsOfFinOrder (V.transportChange (ProjectiveModel.holomorphicTurn hf hr hr')) := by
  obtain ⟨P⟩ := V.exists_integralPresentation hs hΓ hl
  let W := P.lattice.variation hs
  have hh := MapClusterPt.continuousAt_comp
    (continuous_subtype_val.comp P.identification.homeo.continuous).continuousAt hb
  have he : (Subtype.val ∘ P.identification.homeo) ∘ (V.hodgePeriodMap hΓ hs ∘ M.point ∘ f) =
      W.polarizedPeriodMap (P.lattice.monodromyGroup_le hs hΓ) ∘ M.point ∘ f := by
    funext t
    exact congrArg Subtype.val (P.periodMap_eq hΓ (M.point (f t)))
  rw [he] at hh
  have h := W.finiteOrder_of_cluster_polarizedPeriod _ P.isometry P.integral hf hr hr' hh
  unfold W at h
  rw [P.lattice.transportChange] at h
  exact isOfFinOrder_of_conjugate _ _ h

include hl in
theorem escape_of_infiniteOrder
    (hf : ∀ t ∈ finiteEnd p R, M.HolomorphicCurveAt f t) (hr : 0 < r) (hr' : r < R)
    (hi : ¬ IsOfFinOrder (V.transportChange (ProjectiveModel.holomorphicTurn hf hr hr')))
    {K : Set (DomainQuotient Γ (V.hodgeDomain x))} (hk : IsCompact K) :
    ∀ᶠ t in 𝓝[≠] p, V.hodgePeriodMap hΓ hs (M.point (f t)) ∉ K := by
  by_contra! hh
  obtain ⟨b,_,hb⟩ := hk.exists_mapClusterPt_of_frequently hh
  exact hi (V.finiteOrder_of_cluster_hodgePeriod hs hΓ hl hf hr hr' hb)

include hl in
theorem hodgePeriod_extension_of_cluster (hR : 0 < R)
    (hf : ∀ t ∈ finiteEnd p R, M.HolomorphicCurveAt f t)
    {b : DomainQuotient Γ (V.hodgeDomain x)}
    (hb : MapClusterPt b (𝓝[≠] p) (V.hodgePeriodMap hΓ hs ∘ M.point ∘ f)) :
    let g := Function.update (V.hodgePeriodMap hΓ hs ∘ M.point ∘ f) p b
    ContinuousAt g p ∧ ∀ S : Set (DomainQuotient Γ (V.hodgeDomain x)), (∀ᶠ t in 𝓝 p, g t ∈ S) →
      ∀ v : DomainQuotient Γ (V.hodgeDomain x) → ℂ, Holomorphic S b v → AnalyticAt ℂ (v ∘ g) p := by
  obtain ⟨m,hm,he⟩ := (V.finiteOrder_of_cluster_hodgePeriod hs hΓ hl hf (half_pos hR) (half_lt_self hR) hb).exists_pow_eq_one
  have hh := congrArg RationalChange.l he
  simp only [RationalChange.pow_l,RationalChange.one_l] at hh
  obtain ⟨a,_,hc,ha⟩ := V.hodgePeriod_extension hs hΓ hl hf (half_pos hR) (half_lt_self hR) hm hh
  letI := V.t2Space_domain hs hΓ hl
  have ht : Tendsto (V.hodgePeriodMap hΓ hs ∘ M.point ∘ f) (𝓝[≠] p) (𝓝 a) := by
    have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] p ≤ 𝓝 p)
    rw [Function.update_self] at ht
    exact ht.congr' (eventually_mem_nhdsWithin.mono fun _ hn => Function.update_of_ne hn ..)
  have he : b = a := eq_of_nhds_neBot (ClusterPt.mono hb ht).neBot
  subst b
  exact ⟨hc,ha⟩

end ZilberPink.Coordinates.Variation
