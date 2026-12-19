import ZilberPink.LocalInertiaFinite
import ZilberPink.FiniteTurnCompact

/-!
# The extension domain is the finite local monodromy locus

The neighborhood can be chosen independently of the basepoint
of a local loop. The finite group is expressed in the marking
at that loop's basepoint.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter PuncturedCube ProjectiveModel
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {U : Set X} {ho : IsOpen U} (V : Variation (M.restrictOpen ho) r)

def FiniteMonodromyAt (x : X) : Prop :=
  ∃ W : Set X, M.Near x (· ∈ W) ∧ ∀ y : U, y.val ∈ W →
    ∃ K : Subgroup (RationalChange r), Finite K ∧
      ∀ γ : Path ((M.restrictOpen ho).point y) ((M.restrictOpen ho).point y),
        (∀ t, ((M.restrictOpen ho).value (γ t)).val ∈ W) → V.transportChange γ ∈ K

def TorsionMonodromyAt (x : X) : Prop :=
  ∃ W : Set X, M.Near x (· ∈ W) ∧
    ∀ y : U, ∀ γ : Path ((M.restrictOpen ho).point y) ((M.restrictOpen ho).point y),
      (∀ t, ((M.restrictOpen ho).value (γ t)).val ∈ W) → IsOfFinOrder (V.transportChange γ)

private theorem order_of_mem {G : Type*} [Group G] (K : Subgroup G) [Finite K] {u : G} (h : u ∈ K) :
    IsOfFinOrder u := by
  let a : K := ⟨u,h⟩
  change IsOfFinOrder (K.subtype a)
  have hi : Function.Injective K.subtype := Subtype.val_injective
  exact hi.isOfFinOrder_iff.mpr (isOfFinOrder_of_finite a)

theorem FiniteMonodromyAt.torsion {V : Variation (M.restrictOpen ho) r} {x : X}
    (h : V.FiniteMonodromyAt x) : V.TorsionMonodromyAt x := by
  obtain ⟨W,hW,h⟩ := h
  refine ⟨W,hW,fun y γ hγ => ?_⟩
  obtain ⟨K,hK,hg⟩ := h y (by simpa only [Path.source,ProjectiveModel.value_point] using hγ 0)
  letI := hK
  exact order_of_mem K (hg γ hγ)

variable [IrreducibleSpace U] (hs : (M.restrictOpen ho).Smooth)
    {z : U} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel hs z Γ) (hb : M.CoordinateBoundary U)

include hl hb in
theorem finiteMonodromyAt_of_cluster {x : X} {b : DomainQuotient Γ (V.hodgeDomain z)}
    (h : MapClusterPt b (𝓝[M.value ⁻¹' U] (M.point x)) (V.openPeriods hs hΓ)) :
    V.FiniteMonodromyAt x := by
  let N := M.restrictOpen ho
  let G := V.monodromyGroup z
  have hG : V.monodromyGroup z ≤ G := le_rfl
  have hm := V.monodromy_domainLevel hs z
  obtain ⟨c,hc⟩ := V.exists_limit_of_cluster_boundary hs hΓ hl hG hm hb h
  have hQ : ∀ e ∈ G, ∀ u t, pairing (V.Q z) (e.l.mulVec u) (e.l.mulVec t) = pairing (V.Q z) u t := by
    rintro _ ⟨γ,rfl⟩
    exact V.transportChange_isometry γ
  have hI : ∀ e ∈ G, e.integral := by
    rintro _ ⟨γ,rfl⟩
    exact V.transportChange_integral γ
  obtain ⟨A,hA,ha⟩ := V.finite_monodromy_near_period hs hG hQ hI c.val
  let W := {y : X | y ∈ U → (V.openPeriods hs hG (M.point y)).val ∈ A}
  have hw : M.Near x (· ∈ W) := (M.eventually_point_iff x (fun y => M.value y ∈ W)).mp
    (eventually_nhdsWithin_iff.mp (((continuous_subtype_val.tendsto c).comp hc).eventually hA))
  have he (u : U) (hu : u.val ∈ W) : V.polarizedPeriodMap hG (N.point u) ∈ A := by
    have ht := hu u.property
    change V.polarizedPeriodMap hG (N.point (openValue U u.val)) ∈ A at ht
    rwa [openValue_eq] at ht
  refine ⟨W,hw,fun y hy => ?_⟩
  obtain ⟨K,hK,hγ⟩ := ha y (he y hy)
  exact ⟨K,hK,fun γ hg => hγ γ (fun t => he (N.value (γ t)) (hg t))⟩

namespace PartialPeriodExtension

variable {V hs hΓ} (E : V.PartialPeriodExtension hs hΓ)

include hl hb in
theorem mem_of_torsionMonodromyAt {x : X} (h : V.TorsionMonodromyAt x) : M.point x ∈ E.B := by
  by_cases hx : x ∈ U
  · exact E.subset hx
  obtain ⟨W,hW,hord⟩ := h
  obtain ⟨d,g,hg,hplot,hlands,_⟩ := hb.parameters hx hW
  have ha : Holomorphic (M.restrictOpen ho) (openValue U ∘ g) := by
    intro t ht
    have hz : t ∈ Metric.ball 0 1 := mem_ball_zero_iff.mpr ((pi_norm_lt_iff zero_lt_one).mpr fun i => (ht i).2)
    exact (hplot t hz).openValue (by simpa only [add_zero] using (hlands ht).1)
  have h₀ : M.Plot g := by simpa only [zero_add] using hplot 0 (Metric.mem_ball_self zero_lt_one)
  rw [← hg,E.mem_iff_finiteTurns hl (fun _ ht => (hlands ht).1) ha h₀.continuousAt_point]
  apply V.finiteTurns_of_torsion ha (W := Subtype.val ⁻¹' W) _ hord
  intro t ht
  change (openValue U (g t)).val ∈ W
  rw [val_openValue (hlands ht).1]
  exact (hlands ht).2

include hl hb in
theorem mem_iff_finiteMonodromyAt [IrreducibleSpace X] (x : X) :
    M.point x ∈ E.B ↔ V.FiniteMonodromyAt x := by
  letI := V.locallyCompactSpace_domain hs hΓ hl
  refine ⟨fun hx => ?_,fun h => E.mem_of_torsionMonodromyAt hl hb h.torsion⟩
  have hd := HorizontalExtension.dense_points M ho (nonempty_coe_sort.mp inferInstance)
  obtain ⟨_,hc⟩ := (E.toPartialLimits.mem_iff_cluster hd).mp hx
  exact V.finiteMonodromyAt_of_cluster hs hΓ hl hb hc

end PartialPeriodExtension
end ZilberPink.Coordinates.Variation
