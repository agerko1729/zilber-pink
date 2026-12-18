import ZilberPink.LocalPeriodFibers
import ZilberPink.PeriodFiberRanks

/-!
# Dimension of a regular period image germ

A regular germ of the closure bounds the intrinsic period
rank from above. If the germ consists of attained periods,
its local coordinates fill a neighborhood. The comparison
by local fibers then gives equality. The source subvariety
may be singular and the quotient may have stabilizers.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter PolarizedQuotient
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r k : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
  (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
  (hI : ∀ e ∈ Γ, e.integral) (hs : M.Smooth) {Y : Subvariety X}
  {p : PolarizedQuotient V.weight V.label (V.Q z) Γ}

include hQ hI hs

theorem regular_periodImage_ranks (hr : RegularQuotient (closure (V.polarizedPeriodImage hΓ Y)) p k) :
    V.data.p Y ≤ (k : ℤ) ∧
      ((∀ᶠ q in 𝓝 p, q ∈ closure (V.polarizedPeriodImage hΓ Y) → q ∈ V.polarizedPeriodImage hΓ Y) →
        (k : ℤ) ≤ V.data.p Y) := by
  let A := V.polarizedPeriodImage hΓ Y
  let P := V.polarizedPeriodMap hΓ ∘ M.point
  have hA : A = P '' (Y : Set X) := V.polarizedPeriodImage_eq_image hΓ Y
  obtain ⟨f, g, hf, hg, _, hg₀, hright, hleft, _⟩ := hr
  have hp : p ∈ closure A := hg₀ ▸ hright.self_of_nhds.1
  obtain ⟨v, hv, he⟩ := hf.exists_extension hQ hI
  obtain ⟨W, hW, hw, hpW⟩ := mem_nhds_iff.mp ((hv.near hQ).and (he.and hleft))
  let U := P ⁻¹' W
  let F := v ∘ P
  have ho : IsOpen (M.value ⁻¹' U) := hw.preimage (V.continuous_polarizedPeriodMap hΓ hs)
  have ha : ∀ x ∈ U, M.GermAnalytic F x :=
    fun x hx => V.germAnalytic_of_frameHolomorphic hΓ hQ hs (hW hx).1
  have hmem {x : X} (hx : x ∈ (Y : Set X)) : P x ∈ closure A :=
    subset_closure (hA.symm ▸ mem_image_of_mem P hx)
  have hrec {x : X} (hx : x ∈ (Y : Set X) ∩ U) : g (F x) = P x := by
    change g (v (P x)) = P x
    rw [(hW hx.2).2.1 (hmem hx.1)]
    exact (hW hx.2).2.2 (hmem hx.1)
  constructor
  · obtain ⟨q, hq, hqW⟩ := ((mem_closure_iff_frequently.mp hp).and_eventually (hw.mem_nhds hpW)).exists
    rw [hA] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    apply V.period_le_of_local_fibers hs ho ha ⟨x, hx, hqW⟩
    intro y hy
    have hb := V.near_polarizedPeriod_eq_iff hΓ hQ hI hs (V.covers y)
    have hu := (M.isOpen_points_iff _).mp ho y hy.2
    exact (hb.and hu).mono fun t ht hy' hh =>
      ht.1.mp ((hrec ⟨hy', ht.2⟩).symm.trans ((congrArg g hh).trans (hrec hy)))
  · intro hlocal
    have ht : Tendsto g (𝓝 0) (𝓝 p) := hg₀ ▸ hg.tendsto
    have hm : F '' ((Y : Set X) ∩ U) ∈ 𝓝 (0 : Vec k) := by
      filter_upwards [hright, ht.eventually hlocal, ht.eventually (hw.mem_nhds hpW)] with t h ha' hW'
      have h' : g t ∈ A := ha' h.1
      rw [hA] at h'
      obtain ⟨x, hx, heq⟩ := h'
      refine ⟨x, ⟨hx, show P x ∈ W from heq.symm ▸ hW'⟩, ?_⟩
      change v (P x) = t
      rw [heq, (hW hW').2.1 h.1, h.2]
    obtain ⟨W', hsub, hopen, hzero⟩ := mem_nhds_iff.mp hm
    have hn : ¬ IsMeagre (F '' ((Y : Set X) ∩ U)) :=
      fun h => not_isMeagre_of_isOpen hopen ⟨_, hzero⟩ (h.mono hsub)
    apply V.le_period_of_nonmeagre_image hs ho ha hn
    intro x _
    exact (V.near_polarizedPeriod_eq_iff hΓ hQ hI hs (V.covers x)).mono
      fun _ h _ hy => congrArg v (h.mpr hy)

theorem regular_periodImage_dimension
    (hr : RegularQuotient (closure (V.polarizedPeriodImage hΓ Y)) p k)
    (ha : ∀ᶠ q in 𝓝 p, q ∈ closure (V.polarizedPeriodImage hΓ Y) → q ∈ V.polarizedPeriodImage hΓ Y) :
    k = (V.data.p Y).toNat := by
  obtain ⟨hl, hu⟩ := V.regular_periodImage_ranks hΓ hQ hI hs hr
  rw [hl.antisymm (hu ha), Int.toNat_natCast]

theorem compact_regular_periodImage_dimension (hc : M.ClassicallyCompact)
    (hr : RegularQuotient (closure (V.polarizedPeriodImage hΓ Y)) p k) :
    k = (V.data.p Y).toNat :=
  V.regular_periodImage_dimension hΓ hQ hI hs hr
    (Eventually.of_forall fun _ h => (V.isClosed_polarizedPeriodImage hΓ hs hc hQ hI Y).closure_subset h)

end ZilberPink.Coordinates.Variation
