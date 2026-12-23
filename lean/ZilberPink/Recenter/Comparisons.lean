import ZilberPink.Recenter.Adjacent
import ZilberPink.Recenter.Ramification
import ZilberPink.Recenter.Correspondences

/-!
# Transport of a rational similarity
-/

/-!
## Highest lines at nearby conjugate points

We keep the flat marking of the first point. Its moving arc
supplies a spanning Taylor germ at the second point too.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open AffinePrincipal Fuchsian Fuchsian.SpinSquare Rotation Matrix Filter PlaneVariation
open scoped Topology
noncomputable section

variable {d m N : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}
    {V : Variation (obj p hp).M 3} {x y : (obj p hp).X} {u v : ℂ → Vec 3}

/-- Both arcs are read in marking x. T maps a target vector
to the conjugate of the corresponding source vector. -/
structure ComparedLine (V : Variation (model p) 3) (x y : part p) (σ : ArithmeticAut)
    (T : Mat 3) (N : ℕ) (u v : ℂ → Vec 3) : Prop where
  det : T.det ≠ 0
  source : MovingConic V.label (V.Q x) (V.H x x) u
  left : ∀ᶠ t in 𝓝 0, shift x (arc d N t) ∈ V.patch x ∧
    u t ∈ piece V.label (V.H x (shift x (arc d N t))) 1
  right : ∀ᶠ t in 𝓝 0, shift y (arc d N t) ∈ V.patch x ∧
    v t ∈ piece V.label (V.H x (shift y (arc d N t))) 1
  analytic : AnalyticAt ℂ v 0
  nonzero : v 0 ≠ 0
  jets : VectorJets σ u (fun t => T.mulVec (v t))

variable {T : Mat 3} {σ : ArithmeticAut}

theorem ComparedLine.value (h : ComparedLine V x y σ T N u v) : T.mulVec (v 0) = σ ∘ u 0 :=
  funext fun i => by simpa using (h.jets i 1).eq 0 (by decide)

theorem ComparedLine.spans (h : ComparedLine V x y σ T N u v)
    (hw : V.weight = 0) (hv : 0 < V.data.p (whole (obj p hp).X)) : SpanningGerm v := by
  have hB := V.polarized x x (V.covers x)
  rw [hw] at hB
  obtain ⟨J⟩ := exists_indices hB (shape_of_adjacent hB (V.adjacent_of_positive_period hv))
  exact SpanningGerm.of_action T h.det (h.jets.spans (h.source.spans J hB))

private theorem moving_of_line (hu : AnalyticAt ℂ u 0) (hz : u 0 ≠ 0)
    (hf : ∀ᶠ t in 𝓝 0, shift x (arc d N t) ∈ V.patch x ∧
      u t ∈ piece V.label (V.H x (shift x (arc d N t))) 1)
    (hw : V.weight = 0) (hn : 0 < (V.pullback (regular_arcMap x N)).data.p
      (whole (AffineLine.Space (punctures x N)))) :
    MovingConic V.label (V.Q x) (V.H x x) u := by
  let W := V.pullback (regular_arcMap x N)
  let o := AffineLine.of 0 (zero_notMem_punctures x N)
  have he : arcMap x N o = x := arcMap_zero _ _ _
  have h : HighestCurve W o u := by
    refine ⟨rfl, hu, hz, ?_⟩
    have hP := (punctures x N).finite_toSet.isClosed.isOpen_compl.eventually_mem (zero_notMem_punctures x N)
    filter_upwards [hf, hP] with t ht hP
    let z := line (punctures x N) t
    change arcMap x N z ∈ V.patch (arcMap x N o) ∧
      u t ∈ piece V.label (V.H (arcMap x N o) (arcMap x N z)) 1
    rw [he, arcMap, show AffineLine.coord z = t from coord_line hP]
    exact ht
  have hm := h.conic hw hn
  change MovingConic V.label (V.Q (arcMap x N o)) (V.H (arcMap x N o) (arcMap x N o)) u at hm
  rwa [he] at hm

variable {L : (obj p hp).M.ImmersedPlot (whole (obj p hp).X) x m}

theorem compared_line (D : V.ArithmeticPatch L) (hi : D.i = x)
    (hw : V.weight = 0) (hv : 0 < V.data.p (whole (obj p hp).X)) :
    ∀ᶠ t in 𝓝 0, ∀ σ : ArithmeticAut, (back p (L.g t)).val = σ ∘ (back p x).val →
      ∃ N u v, ComparedLine V x (L.g t) σ ((σ.toRingHom.mapMatrix (D.c 0))⁻¹ * D.c t) N u v := by
  obtain ⟨N, hN⟩ := exists_moving_arc x hv
  have hB := V.polarized x x (V.covers x)
  rw [hw] at hB
  have hshape := shape_of_adjacent hB (V.adjacent_of_positive_period hv)
  obtain ⟨i, h₀⟩ := hshape.top
  have ha := adjacent_columns hp D hi i (fun j => (hshape.hi j).trans_eq h₀.symm)
  have ht := L.plot.eventually_of_near (L.center.symm ▸ V.openPatch x x (V.covers x))
  filter_upwards [ha, ht, (analytic_det_frame D.analytic).continuousAt.eventually_ne D.invertible]
    with t h hpatch hd σ he
  rw [L.center] at hpatch
  let T := (σ.toRingHom.mapMatrix (D.c 0))⁻¹ * D.c t
  let E := (D.c t)⁻¹ * (D.c 0).map σ
  have hu : T * E = 1 := by
    change ((D.c 0).map σ)⁻¹ * D.c t * ((D.c t)⁻¹ * (D.c 0).map σ) = 1
    rw [mul_assoc, mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hd),
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (map_det D.invertible))]
  let u := arcColumn hp D N i x
  let v := arcColumn hp D N i (L.g t)
  obtain ⟨hU, hV, hj⟩ := h σ he N
  have hm (y : part p) (w : ℂ → Vec 3) (h : ColumnGerm V x y N i w) (hy : y ∈ V.patch x) :
      ∀ᶠ t in 𝓝 0, shift y (arc d N t) ∈ V.patch x ∧ w t ∈ piece V.label (V.H x (shift y (arc d N t))) 1 := by
    filter_upwards [(arc_tendsto d N).eventually ((near_iff_shift y _).mp (V.openPatch x y hy)), h.mem] with a hh hk
    exact ⟨hh, h₀ ▸ hk.2⟩
  have hl := hm x u hU (V.covers x)
  refine ⟨N, u, v, det_ne_zero_of_right_inverse hu, moving_of_line hU.analytic hU.mem.self_of_nhds.1 hl hw hN,
    hl, hm (L.g t) v hV hpatch, hV.analytic, hV.mem.self_of_nhds.1, ?_⟩
  change VectorJets σ u (fun t => T.mulVec (v t))
  intro j n
  apply related_iff.mpr
  refine ⟨analyticAt_pi_iff.mp hU.analytic j, analyticAt_pi_iff.mp (analytic_action hV.analytic) j, fun k _ => ?_⟩
  rw [jet_mulVec T hV.analytic]
  have hEq := hj k
  change E.mulVec (σ ∘ fun j => iteratedDeriv k (fun s => u s j) 0) =
    (fun j => iteratedDeriv k (fun s => v s j) 0) at hEq
  rw [←hEq, mulVec_mulVec, hu, one_mulVec]
  rfl

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Rational correspondences between neighboring conjugate marks

A matched source arc gives a matched target arc first over the
complex numbers. Arithmeticity of special subvarieties on the product
supplies a rational match. Spanning forces the two projectivities
to coincide.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open AffinePrincipal Fuchsian Fuchsian.SpinSquare Rotation Matrix Filter FrameConjugate
open scoped Topology
noncomputable section

variable {d N M : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}
    {V W : Variation (obj p hp).M 3} {x y : (obj p hp).X} {σ : ArithmeticAut}
    {S T : Mat 3} {u v u' v' : ℂ → Vec 3} {R : RationalChange 3}

private theorem matched_arcs (hV : ComparedLine V x y σ S N u u') (hW : ComparedLine W x y σ T M v v')
    (hw : W.weight = 0) (hw' : 0 < W.data.p (whole (obj p hp).X))
    (hR : Cross.Similarity (V.Q x) (W.Q x) R)
    (he : R.l.mulVec '' piece V.label (V.H x x) 1 = piece W.label (W.H x x) 1) :
    ∃ (n : ℕ) (s s' : ℂ → ℂ), 0 < n ∧ (∀ k, Related σ.toRingEquiv k s s') ∧ s 0 = 0 ∧ s' 0 = 0 ∧
      (∀ᶠ t in 𝓝 0, ∃ c : ℂ, R.l.mulVec (u (t^n)) = c • v (s t)) ∧
      Carries (T⁻¹ * (R.l * S)) (fun t => u' (t^n)) (v' ∘ s') := by
  have hB := W.polarized x x (W.covers x)
  rw [hw] at hB
  obtain ⟨J⟩ := exists_indices hB (shape_of_adjacent hB (W.adjacent_of_positive_period hw'))
  have h₀ : R.l.mulVec (u 0) ∈ piece W.label (W.H x x) 1 := he ▸ Set.mem_image_of_mem _ hV.source.high
  have hσ : R.l.map σ = R.l := by
    ext i j
    obtain ⟨q, hq⟩ := R.l_rat i j
    change σ (R.l i j) = R.l i j
    rw [←hq, map_ratCast]
  have hh := hV.jets.action R.l
  rw [hσ] at hh
  obtain ⟨n, s, s', hn, hr, hz, hz', hm, hk⟩ :=
    conjugate_conics J hB (hV.source.transport hR h₀) hW.source hh hW.jets hW.det
  exact ⟨n, s, s', hn, hr, hz, hz', hm, by simpa only [Carries, mulVec_mulVec, mul_assoc] using hk⟩

/-- The returning rational similarity is allowed to differ
from the one at the original center. -/
theorem returns_similarity (ha : PrimeChart.ArithmeticProjection.Algebraic p)
    (hy : σ ∘ (back p x).val = (back p y).val)
    (hV : ComparedLine V x y σ S N u u') (hW : ComparedLine W x y σ T M v v')
    (hv : V.weight = 0) (hw : W.weight = 0)
    (hv' : 0 < V.data.p (whole (obj p hp).X)) (hw' : 0 < W.data.p (whole (obj p hp).X))
    (hR : Cross.Similarity (V.Q x) (W.Q x) R)
    (he : R.l.mulVec '' piece V.label (V.H x x) 1 = piece W.label (W.H x x) 1) :
    ∃ e : RationalChange 3, Cross.Similarity (V.Q x) (W.Q x) e ∧
      e.l.mulVec '' piece V.label (V.H x y) 1 = piece W.label (W.H x y) 1 ∧
      ∃ c : ℂ, T * e.l = c • (R.l * S) := by
  obtain ⟨n, s, s', hn, hr, hz, hz', hm, hc⟩ := matched_arcs hV hW hw hw' hR he
  let f := fun t : ℂ => t^n
  have hf (k) : Related σ.toRingEquiv k f f := Related.id.pow _
  have hf₀ : f 0 = 0 := zero_pow hn.ne'
  have hf' : Tendsto f (𝓝 0) (𝓝 0) := by simpa [hf₀] using (hf 0).first.continuousAt.tendsto
  have hs : Tendsto s (𝓝 0) (𝓝 0) := by simpa [hz] using (hr 0).first.continuousAt.tendsto
  have hs' : Tendsto s' (𝓝 0) (𝓝 0) := by simpa [hz'] using (hr 0).second.continuousAt.tendsto
  let U := u' ∘ f
  let Z := v' ∘ s'
  have hU : AnalyticAt ℂ U 0 := hV.analytic.comp_of_eq (hf 0).first hf₀
  have hZ : AnalyticAt ℂ Z 0 := hW.analytic.comp_of_eq (hr 0).second hz'
  have hu : U 0 ≠ 0 := by simpa [U, hf₀] using hV.nonzero
  have hz'' : Z 0 ≠ 0 := by simpa [Z, hz'] using hW.nonzero
  have hspan : SpanningGerm U := (hV.spans hv hv').power hV.analytic hn
  have hunit := isUnit_iff_ne_zero.mpr hW.det
  have hT : (T⁻¹ * (R.l * S)).det ≠ 0 := by
    rw [det_mul, det_mul]
    exact mul_ne_zero (T.isUnit_nonsing_inv_det hunit).ne_zero (mul_ne_zero R.det_left_ne_zero hV.det)
  obtain ⟨e, he', hc', hline⟩ := transport_match hp ha V W hv hw hv' hw' (N := N) (M := M) hy hf hr hf₀ hz hR (by
    filter_upwards [hm, hf'.eventually hV.left, hs.eventually hW.left,
      hf'.eventually (hV.source.analytic.continuousAt.eventually_ne hV.source.nonzero)] with t hh h₁ h₂ h₃
    obtain ⟨c, hc⟩ := hh
    exact ⟨h₁.1, h₂.1, _, h₃, h₁.2, hc.symm ▸ FiniteMonodromy.columns_smul h₂.2 c⟩)
    hU hspan hu hZ (hspan.of_carries hZ hz'' hT hc) hz'' (by
      filter_upwards [hf'.eventually hV.right, hs'.eventually hW.right] with t h₁ h₂
      exact ⟨h₁.1, h₂.1, h₁.2, h₂.2⟩)
  obtain ⟨c, heq⟩ := projective_rigidity hU hZ hspan (fun h => hz'' h.self_of_nhds) hT hc' hc
  refine ⟨e, he', hline, c, ?_⟩
  rw [heq, mul_smul_comm, mul_nonsing_inv_cancel_left _ _ hunit]

end
end ZilberPink.Coordinates.FlagJets.Recenter
