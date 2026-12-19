import ZilberPink.BranchAlgebraic
import ZilberPink.BranchPeriod
import ZilberPink.ABUAnalytic
import ZilberPink.ABUClosure

/-! # Comparing an integral period map admitting compact sets of lifts with a parametrized branch -/

namespace ZilberPink.Coordinates.Variation

open Filter Set DomainQuotient
open scoped Topology
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [IrreducibleSpace X] [IrreducibleSpace Y]
    {n d r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel Y d} (V : Variation M r) (hs : M.Smooth)
    {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral) (hN : ∀ e ∈ Γ, MapsTo e.act (V.genericGroup z) (V.genericGroup z))

include hl hQ hI hN in
theorem isClosed_singular_of_branch (hpr : CompactLifts (V.hodgePeriodMap hΓ hs)) (ht : N.Smooth)
    (P : BranchMap N Γ (V.hodgeDomain z) (V.data.p (whole X)).toNat) (hg : P.GenericOrders)
    (f : Y → X) (he : ∀ y, P.val y = V.hodgePeriodMap hΓ hs (M.point (f y)))
    (hR : IsClosed {t : N.Product M | V.chosenPeriodMap hΓ (f t.fst) = V.chosenPeriodMap hΓ t.snd}) :
    IsClosed (f ⁻¹' (V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ)) := by
  letI := V.t2Space_domain hs hΓ hl
  letI := V.locallyCompactSpace_domain hs hΓ hl
  let S := V.domainBranch hs hΓ hQ hI (V.hodgeDomain_locallySaturated hQ hN hs) (V.period_mem_hodgeDomain hΓ hs) rfl
  have hP : range P.map ⊆ range S.map := by rintro u ⟨t,rfl⟩;exact ⟨M.point (f (N.value t)),(he _).symm⟩
  have hR' : IsClosed {t : N.Product M | P.val t.fst = S.val t.snd} := by
    have hh (t : N.Product M) : P.val t.fst = S.val t.snd ↔ V.chosenPeriodMap hΓ (f t.fst) = V.chosenPeriodMap hΓ t.snd := by
      rw [he,Subtype.ext_iff]
      change V.polarizedPeriodMap hΓ (M.point (f t.fst)) = V.polarizedPeriodMap hΓ (M.point t.snd) ↔ _
      rw [← (PolarizedQuotient.forget_injective Γ).eq_iff,V.forget_polarizedPeriodMap,V.forget_polarizedPeriodMap,M.value_point,M.value_point]
    simpa only [hh] using hR
  let A := V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X)
  have hA : A = range S.map := V.domainPeriodImage_whole_eq_range hs hΓ
  have hc : IsClosed A := V.isClosed_domainPeriodImage_of_compactLifts hs hΓ hl hpr
  have hz (x) (k : ℕ) (L : EmbeddingChart (P.val x) k) :
      ComplexGerms.ZerosAt (L.coord '' (range S.map ∩ L.region)) (P.coord L x) := by
    have hx : P.val x ∈ A := hA.symm ▸ hP (mem_range_self _)
    obtain ⟨R⟩ := V.embedded_periodImage_of_compactLifts hs hΓ hl hpr L hx
    rw [← hA]
    exact R.zerosAt ⟨_,⟨hx,L.mem⟩,rfl⟩
  have h := P.isClosed_irregular S ht hs hP hpr hR' hz (fun x hx =>
    (P.near (V.eventually_regular_domain hs hΓ hl (hA ▸ hc) hx)).mono fun y hy => hy (hP (mem_range_self _))) hg
  have hh (x : Y) : V.chosenPeriodMap hΓ (f x) ∈ V.hodgeSingular hΓ ↔ ¬ Regular (range S.map) (P.val x) (V.data.p (whole X)).toNat := by
    rw [V.mem_hodgeSingular_iff hΓ hs,← he,← hA,← hc.closure_eq]
    refine not_congr ⟨fun ⟨j,hj⟩ => ?_,fun h => ⟨_,h⟩⟩
    have he' := V.regular_domainPeriodImage_dimension hs hΓ hl hj (Eventually.of_forall fun _ hu => hc.closure_subset hu)
    exact he' ▸ hj
  rwa [show f ⁻¹' (V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ) = _ from Set.ext hh]

end
end ZilberPink.Coordinates.Variation
