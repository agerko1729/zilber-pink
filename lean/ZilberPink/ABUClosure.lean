import ZilberPink.ABUDimension
import ZilberPink.ABPDescent
import ZilberPink.ClosedDomainSingular
import ZilberPink.GOExtension
import ZilberPink.MTPullbackRanks

/-!
# Period-image closures under regular pullback

In the target domain, the closure for a subvariety of the source
agrees with the period closure for its Zariski image closure.
For a dominant map whose target has closed period images, dense
regular classes of the prescribed dimension occur in the actual
image of each subvariety of the source.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter DomainQuotient
open scoped Topology

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
    [IrreducibleSpace X] [IrreducibleSpace T] {n m r : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m}
    (V : Variation M r) {f : T → X} (hf : N.RegularInCharts M f)
    (hs : M.Smooth) (ht : N.Smooth) {z : T} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup (f z) ≤ Γ) (hΓ' : (V.pullback hf).monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel hs (f z) Γ) (hd : DenseRange f) (Y : Subvariety T)

include hs in
theorem pullback_periodImage_closure_subvariety :
    closure ((V.pullback hf).domainPeriodImage hΓ' (V.hodgeDomain (f z)) Y) =
      closure (V.domainPeriodImage hΓ (V.hodgeDomain (f z)) (hf.imageClosure Y)) := by
  let W := V.pullback hf
  let D := V.hodgeDomain (f z)
  let P := V.hodgePeriodMap hΓ hs
  have hm : ∀ x, W.polarizedPeriodMap hΓ' x ∈ PolarizedQuotient.mk Γ '' D := by
    intro x
    rw [V.pullback_polarizedPeriodMap hf hΓ hΓ']
    exact V.period_mem_hodgeDomain hΓ hs _
  have he : W.domainPeriodMap hΓ' D hm = P ∘ hf.onPoints :=
    funext fun x => Subtype.ext (V.pullback_polarizedPeriodMap hf hΓ hΓ' x)
  have hi : hf.onPoints '' (N.value ⁻¹' (Y : Set T)) = M.point '' (f '' (Y : Set T)) := by
    ext u
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨_,⟨N.value t,ht,rfl⟩,rfl⟩
    · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
      exact ⟨N.point t,ht,rfl⟩
  have hx : (P ∘ hf.onPoints) '' (N.value ⁻¹' (Y : Set T)) = P '' (M.point '' (f '' (Y : Set T))) := by
    rw [← hi, image_image P hf.onPoints]
    rfl
  rw [W.domainPeriodImage_eq_image hΓ' D hm, V.hodgePeriodImage_eq hΓ hs, he]
  change closure ((P ∘ hf.onPoints) '' (N.value ⁻¹' (Y : Set T))) = closure (P '' (M.value ⁻¹' (hf.imageClosure Y : Set X)))
  rw [hx,hf.imageClosure_classical Y]
  refine Subset.antisymm (closure_mono (image_mono subset_closure)) (closure_minimal ?_ isClosed_closure)
  rintro _ ⟨t, h, rfl⟩
  exact map_mem_closure (V.continuous_hodgePeriodMap hΓ hs) h fun _ hu => mem_image_of_mem P hu

include hl ht hd in
theorem pullback_period_dimension_of_closed
    (hc : IsClosed (V.domainPeriodImage hΓ (V.hodgeDomain (f z)) (hf.imageClosure Y))) :
    let W := V.pullback hf
    let A := W.domainPeriodImage hΓ' (W.hodgeDomain z) Y
    (∀ p k, Regular (closure A) p k → k = (W.data.p Y).toNat) ∧
      closure {p ∈ A | Regular (closure A) p (W.data.p Y).toNat} = closure A := by
  dsimp only
  rw [V.pullback_hodgeDomain hf hs ht hd z,V.pullback_period hf hs Y]
  let A := (V.pullback hf).domainPeriodImage hΓ' (V.hodgeDomain (f z)) Y
  let B := V.domainPeriodImage hΓ (V.hodgeDomain (f z)) (hf.imageClosure Y)
  let k := (V.data.p (hf.imageClosure Y)).toNat
  change (∀ p l, Regular (closure A) p l → l = k) ∧
    closure {p ∈ A | Regular (closure A) p k} = closure A
  have he : closure A = closure B := V.pullback_periodImage_closure_subvariety hf hs hΓ hΓ' Y
  constructor
  · intro p l hr
    rw [he] at hr
    exact V.regular_domainPeriodImage_dimension hs hΓ hl hr (Eventually.of_forall fun _ hu => hc.closure_subset hu)
  refine Subset.antisymm (closure_mono fun _ h => h.1) ?_
  have hb : closure B ⊆ closure {p ∈ B | Regular (closure B) p k} :=
    closure_minimal (V.dense_regular_domainPeriodImage_of_closed hs hΓ hl _ hc) isClosed_closure
  refine he.le.trans (hb.trans (closure_minimal ?_ isClosed_closure))
  rintro p ⟨hp,hr⟩
  rw [← he] at hr
  have hp' : p ∈ closure A := he.symm ▸ subset_closure hp
  apply mem_closure_iff_frequently.mpr
  exact ((mem_closure_iff_frequently.mp hp').and_eventually
    (V.eventually_regular_domain hs hΓ hl isClosed_closure hr)).mono fun q hq =>
      ⟨hq.1,hq.2 (subset_closure hq.1)⟩

end ZilberPink.Coordinates.Variation
