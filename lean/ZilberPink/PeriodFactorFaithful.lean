import ZilberPink.PeriodFactorOptima
import ZilberPink.DenseRealization

/-!
# Testing only faithful spreads on curves in period dimension one

Shrink a curve with surjective fundamental group to an open
admitting faithful spreads. Its variation still has full period
dimension. This allows the higher-dimensional source tests in
period dimension one to be omitted in the dense-open reduction.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r)

theorem exists_faithful_curve_one (hp : V.data.p (whole A.X) = 1) :
    ∃ (B : ModelObj) (f : B.X → A.X) (hf : B.M.RegularInCharts A.M f), sdim (whole B.X) = 1 ∧
      (V.pullback hf).data.p (whole B.X) = 1 ∧ (∀ z, Nonempty (FaithfulSpread B z)) := by
  obtain ⟨C⟩ := A.M.exists_surjective_curve A.smooth
  obtain ⟨P,hP⟩ := C.C.exists_faithful_piece
  have he : P.regular.imageClosure (whole P.B.X) = whole C.C.X := by
    apply SetLike.coe_injective
    change closure (P.val '' univ) = _
    rw [image_univ,P.closure_range]
  have hd : sdim (whole C.C.X) = 1 := by simp only [sdim,← C.proj.smooth.eq_height,Nat.cast_one]
  refine ⟨P.B,_,C.regular.comp P.regular,?_,?_,hP⟩
  · rw [← P.regular.sdim_imageClosure_eq_of_injOn _ P.embedding.injective.injOn,he,hd]
  change ((V.pullback C.regular).pullback P.regular).data.p _ = _
  rw [(V.pullback C.regular).pullback_period P.regular C.C.smooth,he,V.pullback_period C.regular A.smooth,
    V.period_surjectiveCurve_full A.smooth C hp.le,hp]

theorem finiteOptima_iff_faithful_curves (hp : V.data.p (whole A.X) = 1) :
    V.FiniteOptima ↔ ∀ (B : ModelObj) (f : B.X → A.X) (hf : B.M.RegularInCharts A.M f),
      sdim (whole B.X) = 1 → (V.pullback hf).data.p (whole B.X) = 1 → (∀ z, Nonempty (FaithfulSpread B z)) →
        (optima (V.pullback hf).data.e (inside univ)).Finite := by
  refine ⟨fun h _ _ hf _ _ _ => h.regular_pullback hf A.smooth _ isClosed_univ,fun h => ?_⟩
  obtain ⟨B,f,hf,hd,hp',hB⟩ := V.exists_faithful_curve_one hp
  have hu : inside (univ : Set B.X) = univ := eq_univ_of_forall fun _ => subset_univ _
  exact (V.finiteOptima_iff_nonconstant_curve A.smooth hp hf (by omega) B.smooth hd.le).mpr (hu ▸ h B f hf hd hp' hB)

theorem finiteOptima_iff_faithful_curves_and_higher :
    V.FiniteOptima ↔ ∀ (B : ModelObj) (f : B.X → A.X) (hf : B.M.RegularInCharts A.M f),
      (∀ z, Nonempty (FaithfulSpread B z)) →
        (sdim (whole B.X) = 1 ∧ (V.pullback hf).data.p (whole B.X) = 1 ∨ 2 ≤ (V.pullback hf).data.p (whole B.X)) →
          (optima (V.pullback hf).data.e (inside univ)).Finite := by
  refine ⟨fun h _ _ hf _ _ => h.regular_pullback hf A.smooth _ isClosed_univ,fun h => ?_⟩
  apply V.finiteOptima_iff_faithful_pullbacks.mpr
  intro B f hf hB
  let W := V.pullback hf
  have hp : 0 ≤ W.data.p (whole B.X) := Int.natCast_nonneg _
  by_cases ha : 2 ≤ W.data.p (whole B.X)
  · exact h B f hf hB (Or.inr ha)
  by_cases he : W.data.p (whole B.X) = 1
  · have hv : W.FiniteOptima := (W.finiteOptima_iff_faithful_curves he).mpr fun C _ hg hd hc hC =>
      h C _ (hf.comp hg) hC (Or.inl ⟨hd,hc⟩)
    exact hv _ isClosed_univ
  have hz : W.data.p (whole B.X) = 0 := by omega
  have hu : W.OrbitSpreadLE univ 1 := by
    intro x _ y _
    have he' := W.pointOrbitRank_eq_of_chosen (z := x) le_rfl
      (W.chosenPeriodMap_constant_on le_rfl B.smooth hz (mem_univ x) (mem_univ y))
    omega
  exact W.finiteOptima_of_orbitSpread hu _ isClosed_univ

end ZilberPink.Coordinates.Variation
