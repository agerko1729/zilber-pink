import ZilberPink.BBTLegendreSlope
import ZilberPink.HodgeCoordinates
import ZilberPink.UpperCharts
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Analysis.Complex.OpenMapping

/-!
# A one-dimensional elliptic domain contains every upper half-plane flag
-/

namespace ZilberPink.Coordinates.UpperCharts

open Function Filter Set DomainQuotient
open scoped Topology UpperHalfPlane Matrix.Norms.Elementwise
noncomputable section

def upperFlag (v : ℍ) : Flags := ⟨frame v 0,frame_flag v.im_pos⟩

theorem continuous_upperFlag : Continuous upperFlag :=
  ((continuous_iff_continuousAt.mpr fun v => (analytic_flag v).continuousAt).comp
    UpperHalfPlane.continuous_coe).subtype_mk _

theorem domain_eq_univ {D : Set Flags} (hc : IsClosed D) (hn : D.Nonempty)
    (hf : FlagInvariant D) (hp : ∀ C : D, Nonempty (Parameter C 1)) : D = univ := by
  have hs (A B : Flags) (ha : A ∈ D) (he : slope A.val = slope B.val) : B ∈ D := by
    obtain ⟨B',hb,hh⟩ := hf _ ⟨A,ha,rfl⟩ _ B.property.1
      ((steps_iff_slope B.property A.property).mpr he.symm)
    exact (Subtype.ext hh : B' = B) ▸ hb
  let W := upperFlag ⁻¹' D
  have hw : W.Nonempty := by
    obtain ⟨C,hC⟩ := hn
    exact ⟨⟨_,(upper_column C.property).2⟩,hs C _ hC (slope_frame _ _).symm⟩
  have ho : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro v hv
    let C : D := ⟨upperFlag v,hv⟩
    obtain ⟨P⟩ := hp C
    let l := fun t : ℂ => (fun _ : Fin 1 => t)
    let g := fun t : ℂ => slope (P.lift (l t)).val.val
    have h₀ : g 0 = (v : ℂ) := by
      change slope (P.lift 0).val.val = _
      rw [P.center]
      exact slope_frame _ _
    have hl : AnalyticAt ℂ l 0 := AnalyticAt.pi fun _ => analyticAt_id
    have ha : AnalyticAt ℂ g 0 :=
      ((analytic_slope (P.lift 0).val.property).comp_of_eq P.analytic rfl).comp_of_eq hl rfl
    rcases ha.eventually_constant_or_nhds_le_map_nhds with he | he
    · obtain ⟨U,hU,hu⟩ := P.unique
      have ht : ∀ᶠ t in 𝓝 (0 : ℂ), l t ∈ U := hl.continuousAt.eventually hU
      obtain ⟨t,ht',ht,hg⟩ := (eventually_mem_nhdsWithin.and ((ht.and he).filter_mono
        (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℂ) ≤ 𝓝 0))).exists
      have heq := hu (l t) ht 0 (mem_of_mem_nhds hU)
        ((steps_iff_slope (P.lift (l t)).val.property (P.lift 0).val.property).mpr hg)
      exact (ht' (congrFun heq 0)).elim
    rw [h₀] at he
    have h : range g ∈ 𝓝 (v : ℂ) := he range_mem_map
    filter_upwards [(UpperHalfPlane.continuous_coe.tendsto v).eventually h] with w hw
    obtain ⟨t,ht⟩ := hw
    exact hs _ _ (P.lift (l t)).property (ht.trans (slope_frame _ _).symm)
  have hw' : W = univ := IsClopen.eq_univ ⟨hc.preimage continuous_upperFlag,ho⟩ hw
  apply eq_univ_of_forall
  intro C
  let v : ℍ := ⟨_,(upper_column C.property).2⟩
  have hv : v ∈ W := hw' ▸ mem_univ _
  exact hs (upperFlag v) C hv (slope_frame _ _)

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ}
    {M : ProjectiveModel X n} (U : UpperCharts M)

theorem hodgeDomain_eq_univ (hs : M.Smooth) (ha : U.variation.data.a (whole X) = 1) (z : X) :
    U.variation.hodgeDomain z = univ := by
  let V := U.variation
  apply domain_eq_univ
  · exact (V.rational_genericGroup hs z).isClosed_genericDomain
      (V.polarized z z (V.covers z)) (V.torus_subset_genericGroup z)
  · exact ⟨_,V.transportedFrame_mem_hodgeDomain hs (.refl (M.point z))⟩
  · exact V.hodgeDomain_flagInvariant z
  intro C
  have h := U.variation.exists_hodgeParameter hs C
  rw [ha] at h
  exact h

end
end ZilberPink.Coordinates.UpperCharts
