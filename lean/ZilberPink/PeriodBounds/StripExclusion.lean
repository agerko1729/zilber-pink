import ZilberPink.PeriodBounds.Compact
import ZilberPink.PeriodBounds.Strips

/-! # Compatibility of the strip marking with a single local transport -/

namespace ZilberPink.Coordinates.Variation

open Filter Matrix Set JointCusp ArcResolution
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r)

open private coherent_matching_in from ZilberPink.PeriodBounds.PeriodSpan

namespace StripChart

variable {A : ModelObj} {V : Variation A.M r} (S : V.StripChart)
  {z : Vec S.k}

theorem analytic_base (hz : z ∈ HalfplaneProduct.upper S.k) : A.M.AnalyticSource S.base z := by
  let q := fun t => down (scale S.cusp.m t)
  have hq : AnalyticAt ℂ q z := (analytic_down _).comp (analytic_scale _ _)
  have h := down_mem (scale_mem S.cusp.positive hz)
  have ht : q z ∈ Metric.ball 0 1 := mem_ball_zero_iff.mpr
    ((pi_norm_lt_iff zero_lt_one).mpr fun i => (h i).2)
  have hn : q z ∈ torus S.k := fun i => (h i).1
  have he : S.base = (A.M.vectorPoint ∘ S.g) ∘ q := by
    funext t
    simp only [base, Function.comp_apply, q, down_scale]
  rw [he]
  intro d f hf he
  exact A.M.vectorPoint_source (S.analytic _ ht) (((Metric.isOpen_ball.eventually_mem ht).and
    (open_torus.eventually_mem hn)).mono fun t ht => (S.source t ht.1 ht.2).1) (S.source _ ht hn).2
    (q ∘ f) (hq.comp_of_eq hf he) (congrArg q he)

def frame (z : Vec S.k) : Mat r := S.cusp.H (z,0)

theorem polarized (hz : z ∈ HalfplaneProduct.upper S.k) :
    Polarized V.weight V.label (V.Q S.cusp.center) (S.frame z) :=
  (S.cusp.pencils.marked (z,0) ⟨hz, Metric.mem_ball_self zero_lt_one⟩).1

/-- A single lattice transport compares the filtration throughout a
neighborhood of any parameter lying in the product of upper half-planes. -/
theorem local_transport (hz : z ∈ HalfplaneProduct.upper S.k) :
    ∃ γ : Path (A.M.point S.cusp.center) (A.M.point (S.base z)),
      ∀ᶠ t in 𝓝 z, ∀ p, (V.transportChange γ).l.mulVec '' step V.label (S.frame t) p =
        step V.label (V.H (S.base z) (S.base t)) p := by
  let q := fun t => z + t
  let g := S.base ∘ q
  have hq : AnalyticAt ℂ q 0 := analyticAt_const.add analyticAt_id
  have h₀ : q 0 = z := add_zero z
  have hg := S.analytic_base hz q hq h₀
  let x := g 0
  let E := range (fun γ : Path (A.M.point S.cusp.center) (A.M.point x) => V.transportChange γ)
  have ha : (q 0, (0 : Vec 0)) ∈ region S.k 0 := ⟨h₀.symm ▸ hz, Metric.mem_ball_self zero_lt_one⟩
  have ht : AnalyticAt ℂ (fun t => (q t, (0 : Vec 0))) 0 := hq.prod analyticAt_const
  obtain ⟨B, hB, hb⟩ := ((S.cusp.pencils.marked _ ha).comp (g := fun t => (q t, (0 : Vec 0))) ht).frame
  have hc : ∀ᶠ t in 𝓝 0, (B t).det ≠ 0 ∧ ∃ e ∈ E,
      ∀ p, step V.label (e.l * B t) p = step V.label (V.H x (g t)) p := by
    filter_upwards [hb, ht.continuousAt.eventually (isOpen_region.eventually_mem ha),
      hg.eventually_of_near (V.open_connectedPatch A.smooth x x (V.mem_connectedPatch x))]
      with t hB ht hx
    obtain ⟨γ,hγ⟩ := S.cusp.transport _ ht
    obtain ⟨δ,hδ⟩ := V.exists_transition_path hx (V.mem_connectedPatch (g t))
    let e := V.transportChange (γ.symm.trans δ)
    have he : e * V.transportChange γ = V.transportChange δ := by
      simp only [e, V.transportChange_trans_mul, V.transportChange_symm, inv_mul_cancel_right]
      rfl
    change (V.transportChange γ).l * V.H (g t) (g t) = S.frame (q t) at hγ
    refine ⟨hB.1,e,mem_range_self _,fun p => ?_⟩
    calc
      _ = e.l.mulVec '' step V.label (S.frame (q t)) p := (columnSpace_mul ..).trans (congrArg (e.l.mulVec '' ·) (hB.2 p))
      _ = step V.label (e.l * S.frame (q t)) p := (columnSpace_mul ..).symm
      _ = _ := by
        rw [← hγ, ← mul_assoc, ← RationalChange.mul_l, he, hδ]
        exact (columnSpace_mul ..).trans (V.transition_step _ _ p)
  obtain ⟨e, he, hc⟩ := coherent_matching_in V E hg hB hc
  have he' : e ∈ range (fun γ : Path (A.M.point S.cusp.center) (A.M.point (S.base z)) => V.transportChange γ) := by
    rw [← show x = S.base z from congrArg S.base h₀]
    exact he
  obtain ⟨γ, rfl⟩ := he'
  have ht : Tendsto (fun t => t - z) (𝓝 z) (𝓝 0) := by
    simpa using (continuous_id.sub continuous_const : Continuous (fun t => t - z)).tendsto z
  refine ⟨γ, ?_⟩
  filter_upwards [ht.eventually hb, ht.eventually hc] with t hB hc p
  have he : q (t - z) = t := by dsimp [q]; abel
  have he' := (columnSpace_mul (V.transportChange γ).l (B (t-z)) {i | p ≤ V.label i}).symm.trans (hc p)
  change _ '' step V.label (B (t-z)) p = _ at he'
  rw [hB.2 p] at he'
  simpa only [g, Function.comp_apply, h₀, he, frame] using he'

end StripChart
end
end ZilberPink.Coordinates.Variation

/-!
## Product neighborhoods inside a marked strip

The conclusion identifies the image in the base. A strip
parametrization may have positive-dimensional fibers.
-/

namespace ZilberPink.Coordinates.HorizontalDimension

open Filter Matrix Set EndHodge GradeProjection
open scoped Topology Matrix.Norms.Elementwise
open private fixed_transport from ZilberPink.PeriodBounds.Compact
noncomputable section

variable {r : ℕ} {L : Submodule ℂ (Mat r)}

private theorem conjugate_product {S : Mat r} (hS : IsUnit S.det) (X Y : Mat r) :
    sandwich S S⁻¹ (X*Y) = sandwich S S⁻¹ X * sandwich S S⁻¹ Y := by
  change S*(X*Y)*S⁻¹ = (S*X*S⁻¹)*(S*Y*S⁻¹)
  simp only [←mul_assoc, nonsing_inv_mul_cancel_right _ _ hS]

private theorem closed_image (hc : GradingLie.Closed L) {S : Mat r} (hS : IsUnit S.det) :
    GradingLie.Closed (L.map (sandwich S S⁻¹)) := by
  rintro _ ⟨X, hx, rfl⟩ _ ⟨Y, hy, rfl⟩
  refine ⟨_, hc X hx Y hy, ?_⟩
  rw [map_sub, conjugate_product hS, conjugate_product hS]

variable {B C : ModelObj} {r : ℕ} {V : Variation B.M r} (S : V.StripChart)
  {z : Vec S.k} {Y : Subvariety B.X} {P₀ : Mat (r*r)}

/-- Test a varying Lie witness in the common marking of the strip. -/
def StripWitness (t : Vec S.k) (P : Mat (r*r)) : Prop :=
  P * P = P ∧ grade V.weight V.label (S.frame t) ∈ fixedSpace P ∧ GradingLie.Closed (fixedSpace P)

/-- The rank of the fixed space together with the point Lie algebra,
computed at the center of the product neighborhood. -/
def stripRank (hz : z ∈ HalfplaneProduct.upper S.k) (P : Mat (r*r)) : ℤ :=
  Filtered.rank (parabolicSpace V.label (S.frame z)) (fixedSpace P ⊔
    lieSpace (rational_pointGroup V.weight V.label (S.frame z) (S.polarized hz).basis))

private theorem transport_witness {t : Vec S.k} {x : B.X} {P : Mat (r*r)}
    (ht : t ∈ HalfplaneProduct.upper S.k) (hy : S.base t ∈ V.patch x) (E : RationalChange r)
    (he : ∀ p, E.l.mulVec '' step V.label (S.frame t) p = step V.label (V.H x (S.base t)) p)
    (h : StripWitness S t P) : Witness V x (S.base t) (E.endChange.act P) := by
  have ha := S.polarized ht
  have hb := V.polarized _ _ hy
  refine ⟨by rw [← E.endChange.act_mul, h.1], ?_⟩
  rw [← fixed_transport E]
  refine ⟨⟨_, h.2.1, E.act_grade V.weight ha.basis hb.basis (E.piece_image_of_step ha hb he)⟩, ?_⟩
  rw [← inv_eq_right_inv E.lv]
  exact closed_image h.2.2 (isUnit_iff_ne_zero.mpr E.det_left_ne_zero)

private theorem transport_rank (hz : z ∈ HalfplaneProduct.upper S.k) (E : RationalChange r)
    (hs : ∀ p, E.l.mulVec '' step V.label (S.frame z) p = step V.label (V.H (S.base z) (S.base z)) p)
    (P : Mat (r*r)) :
    Filtered.rank (parabolicSpace V.label (V.H (S.base z) (S.base z)))
      (fixedSpace (E.endChange.act P) ⊔ V.pointLieSpace (S.base z)) ≤ stripRank S hz P := by
  let x := S.base z
  let L := lieSpace (rational_pointGroup V.weight V.label (S.frame z) (S.polarized hz).basis)
  have he := E.piece_image_of_step (S.polarized hz) (V.polarized _ _ (V.covers x)) hs
  have hL : V.pointLieSpace x ≤ L.map (sandwich E.l E.v) := by
    intro X hX
    exact ⟨E.reverse.act X, E.reverse.maps_lie (E.reverse.maps_group (fun p => E.reverse_image (he p))) hX,
      E.act_reverse X⟩
  rw [← fixed_transport E]
  refine (Filtered.rank_mono _ (sup_le_sup_left hL _)).trans ?_
  rw [← Submodule.map_sup]
  apply le_of_eq
  apply Filtered.rank_map_of_iff
  intro X _
  change E.act X ∈ parabolic V.label (V.H x x) ↔ X ∈ parabolic V.label (S.frame z)
  refine ⟨fun hX => ?_, fun hX => E.maps_parabolic hs hX⟩
  simpa using E.reverse.maps_parabolic (fun p => E.reverse_image (hs p)) hX

/-- Inside a fixed regular family of dimension at most one, nearby
witnesses in the strip marking can only lie over the same base point. -/
theorem strip_exclusion (hz : z ∈ HalfplaneProduct.upper S.k)
    {A : C.X → Mat (r*r)} {T : Subvariety C.X} (hT : sdim T ≤ 1) (hA : RegularMatrix C A)
    (hc : ∀ W ≤ Y, point (S.base z) < W → stripRank S hz P₀ < V.data.e W) :
    ∀ᶠ u : Vec S.k × Mat (r*r) in 𝓝 (z, P₀), S.base u.1 ∈ (Y : Set B.X) →
      u.2 ∈ A '' (T : Set C.X) → StripWitness S u.1 u.2 → S.base u.1 = S.base z := by
  let x := S.base z
  obtain ⟨γ, hγ⟩ := S.local_transport hz
  let E := V.transportChange γ
  let J := E.endChange
  have hr : RegularMatrix C (fun t => J.act (A t)) :=
    ((RegularMatrix.const C J.l).mul hA).mul (RegularMatrix.const C J.v)
  have hk := transport_rank S hz E hγ.self_of_nhds P₀
  obtain ⟨U, hU, hn⟩ := local_exclusion (CurveParameters.of_sdim hT hr)
    (fun W hW h => hk.trans_lt (hc W hW h))
  have hp : ∀ᶠ P in 𝓝 P₀, J.act P ∈ U :=
    (sandwich J.l J.v).toContinuousLinearMap.continuous.continuousAt.eventually hU
  have hy := (V.openPatch _ _ (V.covers x)).and hn
  have hf := ProjectiveModel.AnalyticSource.continuousAt (S.analytic_base hz)
  have hv (p : B.X → Prop) (h : B.M.Near x p) : ∀ᶠ t in 𝓝 z, p (S.base t) :=
    hf.eventually ((B.M.eventually_point_iff x (p ∘ B.M.value)).mpr h)
  have ht := hv _ hy
  have hu := (HalfplaneProduct.isOpen_upper _).eventually_mem hz
  filter_upwards [continuous_fst.continuousAt.eventually (hu.and (hγ.and ht)),
    continuous_snd.continuousAt.eventually hp] with u hu hp hY he hw
  obtain ⟨t, hT, ht⟩ := he
  exact hu.2.2.2 hY _ hp ⟨t, hT, congrArg J.act ht⟩ (transport_witness S hu.1 hu.2.2.1 E hu.2.1 hw)

theorem optimal_strip_exclusion (hz : z ∈ HalfplaneProduct.upper S.k)
    {A : C.X → Mat (r*r)} {T : Subvariety C.X} (hT : sdim T ≤ 1) (hA : RegularMatrix C A)
    (ho : point (S.base z) ∈ optima V.data.e (inside (Y : Set B.X)))
    (hc : stripRank S hz P₀ ≤ V.pointOrbitRank (S.base z)) :
    ∀ᶠ u : Vec S.k × Mat (r*r) in 𝓝 (z, P₀), S.base u.1 ∈ (Y : Set B.X) →
      u.2 ∈ A '' (T : Set C.X) → StripWitness S u.1 u.2 → S.base u.1 = S.base z := by
  apply strip_exclusion S hz hT hA
  intro W hW hx
  have h := ho.2 W hW hx
  rw [V.source_defect_point] at h
  exact hc.trans_lt h

/-- The full point Lie projector satisfies both the witness test and
the center rank condition, without any denominator cutoff. -/
theorem strip_projector (hz : z ∈ HalfplaneProduct.upper S.k)
    (P : GradingProjector.Projector (form (V.Q S.cusp.center))
      (subspace (lieSpace (rational_pointGroup V.weight V.label (S.frame z) (S.polarized hz).basis)))) :
    StripWitness S z P.val ∧ stripRank S hz P.val = V.pointOrbitRank (S.base z) := by
  unfold StripWitness stripRank
  rw [fixedSpace_eq P, sup_idem]
  refine ⟨⟨P.mul_eq P, grade_mem_lie _ _ _ (S.polarized hz).basis, GradingLie.closed_lie _⟩, ?_⟩
  obtain ⟨γ, hγ⟩ := S.local_transport hz
  let E := V.transportChange γ
  have he := E.piece_image_of_step (S.polarized hz) (V.polarized _ _ (V.covers (S.base z))) hγ.self_of_nhds
  unfold Variation.pointOrbitRank Variation.pointLieSpace
  rw [← orbitRank_eq_filtered, ← orbitRank_eq_filtered]
  apply congrArg (fun p => (maxRank r p : ℤ))
  funext k
  exact propext (E.domain_rank he hγ.self_of_nhds)

end
end ZilberPink.Coordinates.HorizontalDimension
