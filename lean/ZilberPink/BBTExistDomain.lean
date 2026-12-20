import ZilberPink.BBTExistChange
import ZilberPink.BBTLegendreDomain

/-!
# The full flag domain in an arbitrary elliptic marking

The open mapping argument of `UpperCharts.domain_eq_univ` applies
in a translated, reordered and reoriented basis.
-/

namespace ZilberPink.Coordinates

open Function Filter Set DomainQuotient UpperCharts
open scoped Topology UpperHalfPlane Matrix.Norms.Elementwise
noncomputable section

namespace ShiftedChange
variable {w : ℤ} {a : Fin 2 → ℤ} {Q : Matrix (Fin 2) (Fin 2) ℚ}
    (S : ShiftedChange w a Q 1 UpperCharts.label UpperCharts.form)

include S in
theorem domain_eq_univ {D : Set (polarizedFrames w a Q)} (hc : IsClosed D) (hn : D.Nonempty)
    (hf : FlagInvariant D) (hp : ∀ C : D, Nonempty (Parameter C 1)) : D = univ := by
  have hs (A B : polarizedFrames w a Q) (ha : A ∈ D)
      (he : slope (S.move A.val) = slope (S.move B.val)) : B ∈ D := by
    obtain ⟨B',hb,hh⟩ := hf _ ⟨A,ha,rfl⟩ _ B.property.1
      (S.steps_iff.mp ((steps_iff_slope (S.maps B.property) (S.maps A.property)).mpr he.symm))
    exact (Subtype.ext hh : B' = B) ▸ hb
  let lFlag := S.frames.symm ∘ upperFlag
  have heL (v : ℍ) : slope (S.move (lFlag v).val) = (v : ℂ) := by
    change slope (S.move (S.reverse.move _)) = _
    rw [S.move_reverse]
    exact slope_frame _ _
  let W := lFlag ⁻¹' D
  have hw : W.Nonempty := by
    obtain ⟨C,hC⟩ := hn
    let v : ℍ := ⟨_,(upper_column (S.maps C.property)).2⟩
    exact ⟨v,hs C _ hC (heL v).symm⟩
  have ho : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro v hv
    let C : D := ⟨lFlag v,hv⟩
    obtain ⟨P⟩ := hp C
    let l := fun t : ℂ => (fun _ : Fin 1 => t)
    let g := fun t : ℂ => slope (S.move (P.lift (l t)).val.val)
    have h₀ : g 0 = (v : ℂ) := by
      change slope (S.move (P.lift 0).val.val) = _
      rw [P.center]
      exact heL v
    have hl : AnalyticAt ℂ l 0 := AnalyticAt.pi fun _ => analyticAt_id
    have ha : AnalyticAt ℂ g 0 :=
      ((analytic_slope (S.maps (P.lift 0).val.property)).comp_of_eq
        ((S.move.analyticAt _).comp_of_eq P.analytic rfl) rfl).comp_of_eq hl rfl
    rcases ha.eventually_constant_or_nhds_le_map_nhds with he | he
    · obtain ⟨U,hU,hu⟩ := P.unique
      have ht : ∀ᶠ t in 𝓝 (0 : ℂ), l t ∈ U := hl.continuousAt.eventually hU
      obtain ⟨t,ht',ht,hg⟩ := (eventually_mem_nhdsWithin.and ((ht.and he).filter_mono
        (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℂ) ≤ 𝓝 0))).exists
      have heq := hu (l t) ht 0 (mem_of_mem_nhds hU)
        (S.steps_iff.mp ((steps_iff_slope (S.maps (P.lift (l t)).val.property)
          (S.maps (P.lift 0).val.property)).mpr hg))
      exact (ht' (congrFun heq 0)).elim
    rw [h₀] at he
    have h : range g ∈ 𝓝 (v : ℂ) := he range_mem_map
    filter_upwards [(UpperHalfPlane.continuous_coe.tendsto v).eventually h] with w hw
    obtain ⟨t,ht⟩ := hw
    exact hs _ _ (P.lift (l t)).property (ht.trans (heL w).symm)
  have hw' : W = univ := IsClopen.eq_univ ⟨hc.preimage (S.frames.symm.continuous.comp continuous_upperFlag),ho⟩ hw
  apply eq_univ_of_forall
  intro C
  let v : ℍ := ⟨_,(upper_column (S.maps C.property)).2⟩
  have hv : v ∈ W := hw' ▸ mem_univ _
  exact hs (lFlag v) C hv (heL v)

end ShiftedChange

namespace Variation
variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ}
    {M : ProjectiveModel X n} (V : Variation M 2)

theorem hodgeDomain_eq_univ_of_elliptic (hs : M.Smooth) (ha : V.data.a (whole X) = 1) (z : X)
    (S : ShiftedChange V.weight V.label (V.Q z) 1 UpperCharts.label UpperCharts.form) :
    V.hodgeDomain z = univ := by
  apply S.domain_eq_univ
  · exact (V.rational_genericGroup hs z).isClosed_genericDomain
      (V.polarized z z (V.covers z)) (V.torus_subset_genericGroup z)
  · exact ⟨_,V.transportedFrame_mem_hodgeDomain hs (.refl (M.point z))⟩
  · exact V.hodgeDomain_flagInvariant z
  intro C
  have h := V.exists_hodgeParameter hs C
  rw [ha] at h
  exact h

end Variation
end
end ZilberPink.Coordinates
