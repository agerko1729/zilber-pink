import ZilberPink.SectorJetData
import ZilberPink.LogarithmicJetSystems
import ZilberPink.ABHArithmetic

/-!
# Flag tests on moving affine germs

The tests vanish at the original sample. Their low
logarithmic height ensures that they vanish on the
implicit germ of the displaced tuple.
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


def ReferenceBounds : Prop :=
  ∃ (v : ℕ → ℕ) (Q : ℕ → Matrix (Fin r) (Fin r) ℚ) (B : ℕ → Mat r)
    (hB : ∀ a, Polarized V.weight V.label (Q a) (B a)), Subpower I v u ∧
    ∀ᶠ a in (I : Filter ℕ), pointBasisHeight V.weight V.label (B a) ≤ 2^(v a) ∧
      Filtered.rank (parabolicSpace V.label (B a))
        (lieSpace (rational_pointGroup V.weight V.label (B a) (hB a).basis)) ≤ V.data.a (Z a) ∧
      frameValue E.S (E.x a) ∈ arithmeticFrameClosure (orbitFrames V.label (pointGroup V.weight V.label (B a)) (B a))

omit [IrreducibleSpace X] in
private theorem flag_continuousAt (a : ℕ) : ContinuousAt (E.flag a) 0 := by
  have h : Continuous (frameValue E.S) := by
    apply continuous_pi; intro i
    apply continuous_pi; intro j
    unfold frameValue
    simp only [eval₂_eq_eval_map]
    exact MvPolynomial.continuous_eval _
  exact h.continuousAt.comp (E.N.chart a).analytic.continuousAt

include hu in
theorem defect_le (hj : E.Tested) (h : E.ReferenceBounds) :
    ∀ᶠ a in (I : Filter ℕ), V.data.e (E.B.Y a) ≤ V.data.e (Z a) := by
  obtain ⟨v,Q,B,hB,hv,h⟩ := h
  obtain ⟨F,hF⟩ := low_flagSystems_of_bits V.weight V.label hB (fun a => V.data.a (Z a))
    hu.2 hv (h.mono fun _ h => h.1)
  have hz : ∀ᶠ a in (I : Filter ℕ), ∀ q ∈ (F a).pullback E.S, eval (E.x a) q = 0 := by
    filter_upwards [h] with a h
    exact ((F a).eval_pullback E.S _).mpr ((F a).vanishes h.2.1 h.2.2)
  have he := (hF _ E.S).eventually_vanish_germ hu E.sample.point E.close E.gap hz (E.N.exactLocus hu.2)
  filter_upwards [E.dim,E.B.contains,E.corrected hu,he,hj] with a hd hle hv he hj
  change V.data.a (E.B.Y a) - sdim (E.B.Y a) ≤ V.data.a (Z a) - sdim (Z a)
  by_cases h : V.data.a (Z a) < V.data.a (E.B.Y a)
  swap
  · exact sub_le_sub (le_of_not_gt h) ((sdim_strictMono (M.height_lt_top _)).monotone hle)
  obtain ⟨J,hj⟩ := hj h
  obtain ⟨v,hi,hz⟩ := hv
  have hdet := (continuous_id.matrix_det.continuousAt.comp (E.flag_continuousAt a)).eventually_ne J.invertible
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
theorem optimal_components (hj : E.Tested) (hr : E.ReferenceBounds) (hM : M.StableOverAlgebraics)
    {A : Set X} (hA : Chow.DefinedOverAlgebraics M.chow A)
    (hz : ∀ᶠ a in (I : Filter ℕ), Z a ∈ optima V.data.e (M.arithmeticInside A)) :
    Z =ᶠ[(I : Filter ℕ)] E.B.Y ∧ Subpower I (M.chartCost ∘ Z) u := by
  have hx := (hz.and E.base.mem).mono fun _ h => h.1.1.1 h.2.1
  obtain ⟨hc,hd⟩ := E.B.small E.base hu.2 hM
  have he : Z =ᶠ[(I : Filter ℕ)] E.B.Y := by
    filter_upwards [hz,E.B.inside_of_defined E.base hu.2 hA hx,hd,E.B.contains,E.defect_le hu hj hr]
      with a ha hy hd hl hh
    by_contra hn
    exact hh.not_gt (ha.2 _ ⟨hy,hd⟩ (lt_of_le_of_ne hl hn))
  refine ⟨he,fun k => ?_⟩
  filter_upwards [he,hc k] with a ha hb
  exact (congrArg (fun Y => M.chartCost Y ^ k) ha).le.trans hb

end SectorJetData
end
end ZilberPink.Coordinates.Variation
