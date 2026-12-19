import ZilberPink.PointSectorFlag

/-!
# Sector defect comparison with a displaced reference flag

As in SectorJetDefect, the correction uses the original
horizontal equations and projected velocities. The
equations of the orbit are supplied at the nearby flag.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Precision Separation Tensor MvPolynomial Module
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)


namespace SectorJetData

variable {V} {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {Z : ℕ → Subvariety X}
    (E : V.SectorJetData I u g Z) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)


omit [IrreducibleSpace X] in
private theorem continuousAt_sectorFlag (a : ℕ) : ContinuousAt (E.flag a) 0 := by
  have h : Continuous (frameValue E.S) := by
    apply continuous_pi; intro i
    apply continuous_pi; intro j
    unfold frameValue
    simp only [eval₂_eq_eval_map]
    exact MvPolynomial.continuous_eval _
  exact h.continuousAt.comp (E.N.chart a).analytic.continuousAt

include hu in
theorem defect_le_nearby (hj : E.Tested) (h : E.NearbyReferenceBounds) :
    ∀ᶠ a in (I : Filter ℕ), V.data.e (E.B.Y a) ≤ V.data.e (Z a) := by
  obtain ⟨v,Q,B,R,hB,hv,hc,h⟩ := h
  obtain ⟨F,hF⟩ := low_flagSystems_of_bits V.weight V.label hB (fun a => V.data.a (Z a))
    hu.2 hv (h.mono fun _ h => h.1)
  have he := E.nearby_flag_germ hu F hF hc (h.mono fun a h => (F a).vanishes h.2.1 h.2.2)
  filter_upwards [E.dim,E.B.contains,E.corrected hu,he,hj] with a hd hle hv he hj
  change V.data.a (E.B.Y a) - sdim (E.B.Y a) ≤ V.data.a (Z a) - sdim (Z a)
  by_cases h : V.data.a (Z a) < V.data.a (E.B.Y a)
  swap
  · exact sub_le_sub (le_of_not_gt h) ((sdim_strictMono (M.height_lt_top _)).monotone hle)
  obtain ⟨J,hj⟩ := hj h
  obtain ⟨v,hi,hz⟩ := hv
  have hdet := (continuous_id.matrix_det.continuousAt.comp (E.continuousAt_sectorFlag a)).eventually_ne J.invertible
  let hG := rational_pointGroup V.weight V.label (B a) (hB a).basis
  have hF : ∀ᶠ t in 𝓝 0,
      (∀ j, Tensor.weight V.weight V.label j < 0 → (rho (F a).D.m (F a).D.k (E.flag a t)⁻¹).mulVec (F a).D.v j = 0) ∧
      Filtered.rank (parabolicSpace V.label (E.flag a t)) (lieSpace hG) ≤ V.data.a (Z a) := by
    filter_upwards [he,hdet] with t he hd
    exact ((F a).test _ hd).mpr (((F a).eval_pullback E.S _).mp he)
  have hZ : sdim (Z a) = E.k := congrArg (fun u : ℕ => (u:ℤ)) hd
  rw [hZ]
  exact (J.defect_le hj v hi hz hG (F a).D (hF.mono fun _ h => h.1)).trans (sub_le_sub_right hF.self_of_nhds.2 _)

include hu in
theorem optimal_components_nearby (hj : E.Tested) (hr : E.NearbyReferenceBounds) (hM : M.StableOverAlgebraics)
    {A : Set X} (hA : Chow.DefinedOverAlgebraics M.chow A)
    (hz : ∀ᶠ a in (I : Filter ℕ), Z a ∈ optima V.data.e (M.arithmeticInside A)) :
    Z =ᶠ[(I : Filter ℕ)] E.B.Y ∧ Subpower I (M.chartCost ∘ Z) u := by
  have hx := (hz.and E.base.mem).mono fun _ h => h.1.1.1 h.2.1
  obtain ⟨hc,hd⟩ := E.B.small E.base hu.2 hM
  have he : Z =ᶠ[(I : Filter ℕ)] E.B.Y := by
    filter_upwards [hz,E.B.inside_of_defined E.base hu.2 hA hx,hd,E.B.contains,E.defect_le_nearby hu hj hr]
      with a ha hy hd hl hh
    by_contra hn
    exact hh.not_gt (ha.2 _ ⟨hy,hd⟩ (lt_of_le_of_ne hl hn))
  refine ⟨he,fun k => ?_⟩
  filter_upwards [he,hc k] with a ha hb
  exact (congrArg (fun Y => M.chartCost Y ^ k) ha).le.trans hb

end SectorJetData
end
end ZilberPink.Coordinates.Variation
