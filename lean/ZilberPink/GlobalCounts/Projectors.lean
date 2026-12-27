import ZilberPink.PeriodBounds.Counting
import ZilberPink.PeriodBounds.Strips
import ZilberPink.PeriodBounds.PeriodSpan
import ZilberPink.CompactCounts.Tangent
import ZilberPink.GlobalCounts.Gap

/-!
# Lie projectors in a logarithmic chart

Deep in a strip of bounded real parts the norm of the marked projector
grows at most linearly in any clearing denominator. A common scalar at each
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

/-- The denominator bound is intrinsic to the point and input. The
witness may depend on the lift and need not be the full point algebra. -/
structure SeparatingProjector (Y : Subvariety A.X) {z : Vec k × Vec d} (_hz : z ∈ region k d) where
  cap : ℤ
  witness : LieWitness V.weight V.label (V.Q P.center) (P.H z) (separationCost V Y (P.value z)) cap
  separates : Separates V Y (P.value z) cap

abbrev SeparatingProjector.val {P : V.PowerCusp f} {Y : Subvariety A.X} {hx : x ∈ region k d}
    (T : P.SeparatingProjector Y hx) := T.witness.P.val

theorem exists_separating {Y : Subvariety A.X} (hx : x ∈ region k d)
    (ho : ZilberPink.point (P.value x) ∈ optima V.data.e (inside (Y : Set A.X))) :
    Nonempty (P.SeparatingProjector Y hx) := by
  obtain ⟨s, hs, hd⟩ := separationCost_spec ho
  obtain ⟨T⟩ := hs.witness
  obtain ⟨γ, he⟩ := P.transport x hx
  have hf : ∀ p, (V.transportChange γ).l.mulVec '' step V.label (V.H (P.value x) (P.value x)) p =
      step V.label (P.H x) p := by
    intro p
    rw [← he]
    exact (columnSpace_mul ..).symm
  obtain ⟨S, _⟩ := T.marked (V.transportChange γ) (V.transportChange_integral γ)
    (V.polarized _ _ (V.covers _)) (P.pencils.marked _ hx).1 (V.transportChange_isometry γ) hf
  exact ⟨s, S, hd⟩

/-- Clearing the projector makes an integral vector of the iterated
endomorphism system. Its polarization norm is controlled by the rank
of the projector, independently of the subalgebra. -/
theorem witness_size (hk : 0 < k) (R : ℝ) :
    ∃ B ε C : ℝ, 1 < B ∧ 0 < ε ∧ 1 ≤ C ∧ ∀ (x : Vec k × Vec d) (_hx : x ∈ region k d),
      (∀ i, B ≤ (x.1 i).im) → (∀ i, |(x.1 i).re| ≤ R) → ‖x.2‖ < ε →
      ∀ {N : ℕ} {s : ℤ} (S : LieWitness V.weight V.label (V.Q P.center) (P.H x) N s),
      ‖pack S.P.val‖ ≤ C * N ∧ BoundedRatios (pack S.P.val) (C * (N : ℝ)^2) := by
  have hM := (P.pencils.endomorphisms P.logs).endomorphisms P.logs.endomorphisms
  obtain ⟨B, ε, L, hB, hε, _, hL, h⟩ := hM.linear_corner P.logs.endomorphisms.endomorphisms (p := 0) rfl hk R
  let C := max 1 (L * (1 + (r : ℝ))^2)
  have hC : 1 ≤ C := le_max_left ..
  refine ⟨B, ε, C, hB, hε, hC, ?_⟩
  intro x hx hz hr hu N s S
  obtain ⟨b, hb, hb', hi⟩ := S.clears
  let D : ℝ := b.natAbs
  have ha : ‖(b : ℂ)‖ = D := by
    rw [Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs]
  have hD : 1 ≤ D := by unfold D; exact_mod_cast Int.natAbs_pos.mpr hb
  have hN : D ≤ N := Nat.cast_le.mpr hb'
  obtain ⟨hv, hs, hq⟩ := projector_middle (P.pencils.marked x hx).1 S.P S.rational S.closed S.contains b hb hi
  let v := pack ((b : ℂ) • S.P.val)
  have hnorm : ‖v‖ ≤ C * D^2 := by
    calc
      ‖v‖ ≤ L * ((1 + (r : ℝ))^2 * D^2) := by
        refine (h x.1 x.2 hz hr hu).2 _ (by positivity) v hv hs (hq.trans ?_)
        rw [Nat.cast_mul, mul_pow, mul_comm]
        gcongr
        exact le_add_of_nonneg_left zero_le_one
      _ ≤ C * D^2 := by rw [← mul_assoc]; gcongr; exact le_max_right ..
  have hc (j) : ‖(b : ℂ) * pack S.P.val j‖ ≤ C * D^2 := (norm_le_pi_norm v j).trans hnorm
  refine ⟨(pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_, b, hb, ?_, fun j => ?_⟩
  · have hh := hc j
    rw [norm_mul, ha, pow_two, ← mul_assoc, mul_comm D] at hh
    exact ((mul_le_mul_iff_left₀ (zero_lt_one.trans_le hD)).mp hh).trans (by gcongr)
  · rw [ha]
    calc
      D ≤ C * D^2 := by
        rw [pow_two, ← mul_assoc]
        exact le_mul_of_one_le_left (zero_le_one.trans hD) (one_le_mul_of_one_le_of_one_le hC hD)
      _ ≤ C * (N : ℝ)^2 := by gcongr
  obtain ⟨u, hu⟩ := hi (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  refine ⟨u, hu.symm, ?_⟩
  rw [hu]
  exact (hc j).trans (by gcongr)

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
theorem witness_scale (hk : 0 < k) (R : ℝ) :
    ∃ B ε C : ℝ, 1 < B ∧ 0 < ε ∧ 1 ≤ C ∧ ∀ H : ℝ, 1 ≤ H →
      ∃ a : ℂ, a ≠ 0 ∧ ‖a‖ ≤ 1 ∧ ∀ (x : Vec k × Vec d) (_hx : x ∈ region k d),
        (∀ i, B ≤ (x.1 i).im) → (∀ i, |(x.1 i).re| ≤ R) → ‖x.2‖ < ε →
        ∀ {N : ℕ} {s : ℤ}, (N : ℝ) ≤ H → ∀ S : LieWitness V.weight V.label (V.Q P.center) (P.H x) N s,
          ‖a • pack S.P.val‖ ≤ 1 ∧ BoundedRatios (a • pack S.P.val) (C * H^3) := by
  obtain ⟨B, ε, L, hB, hε, hL, h⟩ := P.witness_size hk R
  refine ⟨B, ε, (L + 1) * L, hB, hε, one_le_mul_of_one_le_of_one_le (by linarith) hL, fun H hH => ?_⟩
  let n := ⌈L * H⌉₊
  have hlo : L * H ≤ n := Nat.le_ceil _
  have hn : 1 ≤ (n : ℝ) := (one_le_mul_of_one_le_of_one_le hL hH).trans hlo
  have hn' : 0 < n := by exact_mod_cast zero_lt_one.trans_le hn
  have hu : (n : ℝ) ≤ (L + 1) * H := by
    have ht := Nat.ceil_lt_add_one (show 0 ≤ L * H by positivity)
    unfold n
    linarith only [ht, hH]
  refine ⟨(n : ℂ)⁻¹, inv_ne_zero (by exact_mod_cast hn'.ne'), ?_, fun x hx hz hr hy N s hc S => ?_⟩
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

theorem witness_preserves {x : Vec k × Vec d} (hx : x ∈ region k d)
    {N : ℕ} {s : ℤ} (T : LieWitness V.weight V.label (V.Q P.center) (P.H x) N s) :
    Preserves T.P.val V.label (P.H x) := by
  have h := (P.pencils.marked x hx).1
  let S := T.P
  have hE := EndHodge.polarized h
  have hS := (balanced_vector hE one_ne_zero S.val).mpr
    (S.commute h T.rational T.closed T.contains)
  rw [vector, one_smul, balanced_single (EndHodge.polarized hE).basis, (EndHodge.polarized hE).piece_iff_steps,
    step_iff hE.basis, unpack_pack, endFiltration_zero] at hS
  intro X hx
  have hv : pack X ∈ step (EndHodge.label V.label) (EndHodge.action (P.H x)) 0 := by
    rw [step_iff h.basis, unpack_pack, endFiltration_zero]
    exact hx
  have ht := hS.1 0 _ hv
  rw [step_iff h.basis, endFiltration_zero] at ht
  exact ht

private theorem full_witness {hx : x ∈ region k d} (S : P.FullProjector hx) :
    ∃ (s : ℤ) (T : LieWitness V.weight V.label (V.Q P.center) (P.H x)
      (lieDenominator V (ZilberPink.point (P.value x))) s), T.P.val = S.val := by
  let y := P.value x
  obtain ⟨γ, he⟩ := P.transport x hx
  obtain ⟨t, ht, _, Q, b, hb, hi, hd⟩ := lieDenominator_spec V (ZilberPink.point y)
  have : t = y := Set.mem_singleton_iff.mp ht
  subst t
  obtain ⟨T, hT⟩ := transport_projector V γ Q
  have h := (P.pencils.marked x hx).1
  have hu := full_eq (V.polarized_transportedFrame γ) h T S he
  have hv := (hT b).mp hi
  rw [hu] at hv
  let G := rational_pointGroup V.weight V.label _ h.basis
  exact ⟨_, ⟨_, S, GradingLie.rational_lie G, GradingLie.closed_lie G,
    grade_mem_lie _ _ _ h.basis, le_rfl, b, hb, hd.le, hv⟩, rfl⟩

/-- The full projector has linear norm and quadratic rational height.
No information about the arithmetic of the base point is used. -/
theorem projector_size (hk : 0 < k) (R : ℝ) :
    ∃ B ε C : ℝ, 1 < B ∧ 0 < ε ∧ 1 ≤ C ∧ ∀ (x : Vec k × Vec d) (hx : x ∈ region k d),
      (∀ i, B ≤ (x.1 i).im) → (∀ i, |(x.1 i).re| ≤ R) → ‖x.2‖ < ε →
      ∀ S : P.FullProjector hx, let D := (lieDenominator V (ZilberPink.point (P.value x)) : ℝ)
      ‖pack S.val‖ ≤ C * D ∧ BoundedRatios (pack S.val) (C * D^2) := by
  obtain ⟨B, ε, C, hb, he, hc, h⟩ := P.witness_size hk R
  refine ⟨B, ε, C, hb, he, hc, fun x hx hz hr hu S => ?_⟩
  obtain ⟨_, T, ht⟩ := full_witness P S
  rw [← ht]
  exact h x hx hz hr hu T

theorem uniform_scale (hk : 0 < k) (R : ℝ) :
    ∃ B ε C : ℝ, 1 < B ∧ 0 < ε ∧ 1 ≤ C ∧ ∀ H : ℝ, 1 ≤ H →
      ∃ a : ℂ, a ≠ 0 ∧ ‖a‖ ≤ 1 ∧ ∀ (x : Vec k × Vec d) (hx : x ∈ region k d),
        (∀ i, B ≤ (x.1 i).im) → (∀ i, |(x.1 i).re| ≤ R) → ‖x.2‖ < ε →
        (lieDenominator V (ZilberPink.point (P.value x)) : ℝ) ≤ H → ∀ S : P.FullProjector hx,
          ‖a • pack S.val‖ ≤ 1 ∧ BoundedRatios (a • pack S.val) (C * H^3) := by
  obtain ⟨B, ε, C, hb, he, hc, h⟩ := P.witness_scale hk R
  refine ⟨B, ε, C, hb, he, hc, fun H hH => ?_⟩
  obtain ⟨a, ha, hn, h⟩ := h H hH
  refine ⟨a, ha, hn, fun x hx hz hr hu hd S => ?_⟩
  obtain ⟨_, T, ht⟩ := full_witness P S
  rw [← ht]
  exact h x hx hz hr hu hd T

theorem full_preserves {x : Vec k × Vec d} {hx : x ∈ region k d} (S : P.FullProjector hx) :
    Preserves S.val V.label (P.H x) := by
  obtain ⟨_, T, ht⟩ := full_witness P S
  rw [← ht]
  exact P.witness_preserves hx T

end
end ZilberPink.Coordinates.Variation.PowerCusp
