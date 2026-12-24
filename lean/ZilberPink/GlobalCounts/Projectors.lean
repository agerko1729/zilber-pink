import ZilberPink.PeriodBounds.Counting
import ZilberPink.PeriodBounds.Strips
import ZilberPink.PeriodBounds.PeriodSpan
import ZilberPink.CompactCounts.Tangent

/-!
# The full Lie projector in a logarithmic chart

Deep in a strip of bounded real parts the norm of the marked projector
grows at most linearly in the Lie denominator. A common scalar at each
cutoff puts all the projectors in the unit ball and keeps their rational
height polynomially bounded. One integral transport compares the
filtration along a plot with the marking at the base point.
-/

namespace ZilberPink.Coordinates.Variation.PowerCusp

open Matrix JointCusp EndHodge RationalAdvance GradingProjector HorizontalDimension
open GradeProjection Set Filter
open private coherent_matching_in from ZilberPink.PeriodBounds.PeriodSpan
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {A : ModelObj} {r k d l : ℕ} {V : Variation A.M r} {f : Vec k × Vec d → A.X}
    (P : V.PowerCusp f) {x : Vec k × Vec d} {q : Vec l → Vec k × Vec d}

def value (x : Vec k × Vec d) := f (power P.m (down x.1), x.2)

abbrev FullProjector (hx : x ∈ region k d) :=
  Projector (form (V.Q P.center)) (subspace (lieSpace
    (rational_pointGroup V.weight V.label (P.H x) (P.pencils.marked x hx).1.basis)))

theorem exists_full (hx : x ∈ region k d) : Nonempty (P.FullProjector hx) := by
  have h := (P.pencils.marked x hx).1
  let G := rational_pointGroup V.weight V.label _ h.basis
  obtain ⟨S, _⟩ := exists_projector_lie h (GradingLie.rational_lie G)
    (GradingLie.closed_lie G) (grade_mem_lie _ _ _ h.basis)
  exact ⟨S⟩

private theorem full_eq {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {B H : Mat r} (hb : Polarized w a Q B) (hh : Polarized w a Q H)
    (S : Projector (form Q) (subspace (lieSpace (rational_pointGroup w a B hb.basis))))
    (T : Projector (form Q) (subspace (lieSpace (rational_pointGroup w a H hh.basis))))
    (he : B = H) : S.val = T.val := by
  subst H
  rw [S.unique T (EndHodge.polarized hb)]

/-- The full projector has linear norm and quadratic rational height.
No information about the arithmetic of the base point is used. -/
theorem projector_size (hk : 0 < k) (R : ℝ) :
    ∃ B ε C : ℝ, 1 < B ∧ 0 < ε ∧ 1 ≤ C ∧ ∀ (x : Vec k × Vec d) (hx : x ∈ region k d),
      (∀ i, B ≤ (x.1 i).im) → (∀ i, |(x.1 i).re| ≤ R) → ‖x.2‖ < ε →
      ∀ S : P.FullProjector hx, let D := (lieDenominator V (ZilberPink.point (P.value x)) : ℝ)
      ‖pack S.val‖ ≤ C * D ∧ BoundedRatios (pack S.val) (C * D^2) := by
  obtain ⟨B, ε, L, hB, hε, hL, h⟩ := P.short_projector hk R
  let C := max 1 L
  have hC : 1 ≤ C := le_max_left ..
  refine ⟨B, ε, C, hB, hε, hC, ?_⟩
  intro x hx hz hr hu S D
  obtain ⟨γ, he, T, b, hb, hb', hi, hp⟩ := h x.1 x.2 hz hr hu
  have ht := full_eq (V.polarized_transportedFrame γ) (P.pencils.marked x hx).1 T S he
  rw [ht] at hi hp
  have ha : ‖(b : ℂ)‖ = D := by
    rw [Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs, hb']
    rfl
  have hD : 1 ≤ D := by
    change 1 ≤ (lieDenominator V (ZilberPink.point (f (power P.m (down x.1), x.2))) : ℝ)
    rw [← hb']
    exact_mod_cast Int.natAbs_pos.mpr hb
  have hc (j) : ‖(b : ℂ) * pack S.val j‖ ≤ C * D^2 :=
    (hp (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _))
  refine ⟨(pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_, b, hb, ?_, fun j => ?_⟩
  · have hh := hc j
    rw [norm_mul, ha, pow_two, ← mul_assoc, mul_comm D] at hh
    exact (mul_le_mul_iff_left₀ (zero_lt_one.trans_le hD)).mp hh
  · rw [ha, pow_two, ← mul_assoc]
    exact le_mul_of_one_le_left (zero_le_one.trans hD) (one_le_mul_of_one_le_of_one_le hC hD)
  obtain ⟨u, hu⟩ := hi (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  exact ⟨u, hu.symm, hu ▸ hc j⟩

private theorem scale_ratios {s n : ℕ} {w : Vec s} {D : ℝ} (hn : 0 < n) (h : BoundedRatios w D) :
    BoundedRatios ((n : ℂ)⁻¹ • w) ((n : ℝ) * D) := by
  obtain ⟨b, hb, hd, hu⟩ := h
  refine ⟨b * (n : ℤ), mul_ne_zero hb (by exact_mod_cast hn.ne'), ?_, fun i => ?_⟩
  · rw [Int.cast_mul, Int.cast_natCast, norm_mul, Complex.norm_natCast, mul_comm]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  obtain ⟨a, ha, hl⟩ := hu i
  refine ⟨a, ?_, hl.trans (le_mul_of_one_le_left ((norm_nonneg _).trans hl) (by exact_mod_cast hn))⟩
  rw [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_assoc,
    mul_inv_cancel_left₀ (by exact_mod_cast hn.ne'), ha]

/-- One nonzero scalar puts all projectors below a given cutoff in the
unit ball. Their rational heights remain polynomial in the cutoff. -/
theorem uniform_scale (hk : 0 < k) (R : ℝ) :
    ∃ B ε C : ℝ, 1 < B ∧ 0 < ε ∧ 1 ≤ C ∧ ∀ H : ℝ, 1 ≤ H →
      ∃ a : ℂ, a ≠ 0 ∧ ‖a‖ ≤ 1 ∧ ∀ (x : Vec k × Vec d) (hx : x ∈ region k d),
        (∀ i, B ≤ (x.1 i).im) → (∀ i, |(x.1 i).re| ≤ R) → ‖x.2‖ < ε →
        (lieDenominator V (ZilberPink.point (P.value x)) : ℝ) ≤ H → ∀ S : P.FullProjector hx,
          ‖a • pack S.val‖ ≤ 1 ∧ BoundedRatios (a • pack S.val) (C * H^3) := by
  obtain ⟨B, ε, L, hB, hε, hL, h⟩ := P.projector_size hk R
  refine ⟨B, ε, (L + 1) * L, hB, hε, one_le_mul_of_one_le_of_one_le (by linarith) hL, fun H hH => ?_⟩
  let n := ⌈L * H⌉₊
  have hlo : L * H ≤ n := Nat.le_ceil _
  have hn : 1 ≤ (n : ℝ) := (one_le_mul_of_one_le_of_one_le hL hH).trans hlo
  have hn' : 0 < n := by exact_mod_cast zero_lt_one.trans_le hn
  have hu : (n : ℝ) ≤ (L + 1) * H := by
    have ht := Nat.ceil_lt_add_one (show 0 ≤ L * H by positivity)
    unfold n
    linarith only [ht, hH]
  refine ⟨(n : ℂ)⁻¹, inv_ne_zero (by exact_mod_cast hn'.ne'), ?_, fun x hx hz hr hy hc S => ?_⟩
  · rw [norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ hn
  obtain ⟨hl, he⟩ := h x hx hz hr hy S
  refine ⟨?_, (scale_ratios hn' he).mono ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div, div_le_one (zero_lt_one.trans_le hn)]
    exact hl.trans ((mul_le_mul_of_nonneg_left hc (zero_le_one.trans hL)).trans hlo)
  calc
    _ ≤ ((L + 1) * H) * (L * H^2) := by gcongr
    _ = _ := by ring

/-- Along a holomorphic plot there is one integral transport comparing
the cusp frame with the marking at its center. -/
theorem coherent_transport (hq : AnalyticAt ℂ q 0) (ha : q 0 ∈ region k d)
    (hg : A.M.Plot (P.value ∘ q)) :
    ∃ γ : Path (A.M.point P.center) (A.M.point (P.value (q 0))),
      ∀ᶠ t in 𝓝 0, ∀ p, (V.transportChange γ).l.mulVec '' step V.label (P.H (q t)) p =
        step V.label (V.H (P.value (q 0)) (P.value (q t))) p := by
  let g := P.value ∘ q
  let x := g 0
  let E := range (fun γ : Path (A.M.point P.center) (A.M.point x) => V.transportChange γ)
  obtain ⟨B, hB, hb⟩ := ((P.pencils.marked _ ha).comp hq).frame
  have hc : ∀ᶠ t in 𝓝 0, (B t).det ≠ 0 ∧ ∃ e ∈ E,
      ∀ p, step V.label (e.l * B t) p = step V.label (V.H x (g t)) p := by
    filter_upwards [hb, hq.continuousAt.eventually (isOpen_region.eventually_mem ha),
      hg.eventually_of_near (V.open_connectedPatch A.smooth x x (V.mem_connectedPatch x))]
      with t hB ht hx
    obtain ⟨γ, hγ⟩ := P.transport _ ht
    obtain ⟨δ, hδ⟩ := V.exists_transition_path hx (V.mem_connectedPatch (g t))
    let e := V.transportChange (γ.symm.trans δ)
    have he : e * V.transportChange γ = V.transportChange δ := by
      simp only [e, V.transportChange_trans_mul, V.transportChange_symm, inv_mul_cancel_right]
      rfl
    change (V.transportChange γ).l * V.H (g t) (g t) = P.H (q t) at hγ
    refine ⟨hB.1, e, mem_range_self _, fun p => ?_⟩
    calc
      _ = e.l.mulVec '' step V.label (P.H (q t)) p := (columnSpace_mul ..).trans (congrArg (e.l.mulVec '' ·) (hB.2 p))
      _ = step V.label (e.l * P.H (q t)) p := (columnSpace_mul ..).symm
      _ = _ := by
        rw [← hγ, ← mul_assoc, ← RationalChange.mul_l, he, hδ]
        exact (columnSpace_mul ..).trans (V.transition_step _ _ p)
  obtain ⟨_, ⟨γ, rfl⟩, hc⟩ := coherent_matching_in V E hg hB hc
  refine ⟨γ, ?_⟩
  filter_upwards [hb, hc] with t hb hc p
  exact ((congrArg ((V.transportChange γ).l.mulVec '' ·) (hb.2 p).symm).trans
    (columnSpace_mul ..).symm).trans (hc p)

/-- Transport carries the marked projector to the chosen one at the base point. -/
theorem center_projector {z : Vec k × Vec d} (hz : z ∈ region k d)
    (S : P.FullProjector hz) (γ : Path (A.M.point P.center) (A.M.point (P.value z)))
    (he : ∀ p, (V.transportChange γ).l.mulVec '' step V.label (P.H z) p =
      step V.label (V.H (P.value z) (P.value z)) p) :
    (V.transportChange γ).endChange.act S.val = (V.gradingProjector (P.value z)).val := by
  let E := V.transportChange γ
  let x := P.value z
  have ha := (P.pencils.marked _ hz).1
  have hb := V.polarized x x (V.covers x)
  have hc := E.piece_image_of_step ha hb he
  let L := lieSpace (rational_pointGroup V.weight V.label (P.H z) ha.basis)
  have hl : E.act '' (L : Set (Mat r)) = (V.pointLieSpace x : Set (Mat r)) := by
    refine subset_antisymm (image_subset_iff.mpr (E.maps_lie (E.maps_group hc))) ?_
    exact fun T hT => ⟨E.reverse.act T, E.reverse.maps_lie (E.reverse.maps_group (fun p => E.reverse_image (hc p))) hT,
      E.act_reverse T⟩
  obtain ⟨S', hs, _⟩ := S.exists_marked (V.transportChange_integral γ) ha.nondegenerate hb.nondegenerate
    (V.transportChange_isometry γ) hl
  rw [← hs, S'.unique (V.gradingProjector x) (EndHodge.polarized hb)]

theorem value_plot (hf : ∀ x, x.1 ∈ PuncturedCube.region k → x.2 ∈ Metric.ball 0 1 → A.M.AnalyticSource f x)
    (hq : AnalyticAt ℂ q 0) (ha : q 0 ∈ region k d) : A.M.Plot (P.value ∘ q) := by
  let u := fun t => (down (scale P.m (q t).1), (q t).2)
  have hu : AnalyticAt ℂ u 0 :=
    ((analytic_down _).comp ((analytic_scale _ _).comp (analyticAt_fst.comp hq))).prod (analyticAt_snd.comp hq)
  have he : P.value ∘ q = f ∘ u := by funext t; simp only [Function.comp_apply, value, u, down_scale]
  rw [he]
  exact hf (u 0) (down_mem (scale_mem P.positive ha.1)) ha.2 u hu rfl

theorem full_preserves {x : Vec k × Vec d} {hx : x ∈ region k d} (S : P.FullProjector hx) :
    Preserves S.val V.label (P.H x) := by
  have h := (P.pencils.marked x hx).1
  let G := rational_pointGroup V.weight V.label _ h.basis
  have hE := EndHodge.polarized h
  have hS := (balanced_vector hE one_ne_zero S.val).mpr
    (S.commute h (GradingLie.rational_lie G) (GradingLie.closed_lie G) (grade_mem_lie _ _ _ h.basis))
  rw [vector, one_smul, balanced_single (EndHodge.polarized hE).basis, (EndHodge.polarized hE).piece_iff_steps,
    step_iff hE.basis, unpack_pack, endFiltration_zero] at hS
  intro X hx
  have hv : pack X ∈ step (EndHodge.label V.label) (EndHodge.action (P.H x)) 0 := by
    rw [step_iff h.basis, unpack_pack, endFiltration_zero]
    exact hx
  have ht := hS.1 0 _ hv
  rw [step_iff h.basis, endFiltration_zero] at ht
  exact ht

end
end ZilberPink.Coordinates.Variation.PowerCusp
