import Mathlib.Topology.MetricSpace.Pseudo.Defs
import ZilberPink.Spectrum.Limits
import ZilberPink.Spectrum.Curvature.Sectors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace ZilberPink.Spectrum.Curvature
variable {X : Type*} [PseudoMetricSpace X]

/-- Sequences staying at bounded distance from the base point
after rescaling the metric by n + 1. -/
def Blow (o : X) := {x : ℕ → X // ∃ R : ℝ, ∀ n : ℕ, ((n:ℝ)+1) * dist (x n) o ≤ R}

end ZilberPink.Spectrum.Curvature

/-!
## Spectral families on rescaled sequences

Transporting a diagonal tensor to the base point bounds the width
of a configuration by the sum of the distances of its entries to
that point. Each rescaled width therefore ranges in a compact interval.
-/

namespace ZilberPink.Spectrum.Curvature
open Filter Tensor
noncomputable section
variable {mode : OrderKind}
variable {X K : Type*} [PseudoMetricSpace X] [Field K] [NumberField K]
  {W : Config X → ℝ}

private theorem width_le_sum (o : X) (F : SpectralFamily K mode W) (hW : ∀ C, 0 ≤ W C)
    (hd : ∀ a b, W (Config.pair a b) = dist a b) (C : Config X) :
    W C ≤ ∑ i, dist (C.point i) o := by
  let D := Config.of (fun _ : C.leg => o)
  have hz := F.compatible D (Config.pair o o) (fun _ => false) rfl 2
  rw [hd, dist_self, zero_mul] at hz
  let A : Raw C.leg K := Raw.diagonal 2
  have ha (i) : Fintype.card (A.site i) = 2 := Fintype.card_fin 2
  have h := F.transport hW A C.point D.point
  change |W C * Real.log (F.eval C 2) - W D * Real.log (F.eval D 2)| ≤
    ∑ i, W (Config.pair (C.point i) o) * Real.log (Fintype.card (A.site i)) at h
  rw [hz, sub_zero, map_ofNat] at h
  simp only [hd, ha, Nat.cast_ofNat, ← Finset.sum_mul] at h
  exact le_of_mul_le_mul_right ((le_abs_self _).trans h) (Real.log_pos (by norm_num))

theorem blow_family (o : X) (F : SpectralFamily K mode W) (hW : ∀ C, 0 ≤ W C)
    (hd : ∀ a b, W (Config.pair a b) = dist a b) :
    ∃ (V : Config (Blow o) → ℝ) (_G : SpectralFamily K mode V), (∀ C, 0 ≤ V C) ∧
      ∀ x y : Blow o, Tendsto (fun n : ℕ => ((n:ℝ)+1) * dist (x.val n) (y.val n))
        (Ultrafilter.of (atTop : Filter ℕ)) (nhds (V (Config.pair x y))) := by
  let f (n : ℕ) (x : Blow o) := x.val n
  let w (n : ℕ) (C : Config (Blow o)) := ((n:ℝ)+1) * W (C.move (f n))
  let B (n : ℕ) : SpectralFamily K mode (w n) := SpectralFamily.scale (F.pull (f n)) ((n:ℝ)+1)
  choose R hR using fun x : Blow o => x.property
  let A := {v : Config (Blow o) → ℝ | ∀ C, v C ∈ Set.Icc 0 (∑ i, R (C.point i))}
  have hA : IsCompact A := isCompact_pi_infinite fun _ => isCompact_Icc
  have hw (n : ℕ) : w n ∈ A := by
    intro C
    have hn : 0 ≤ (n:ℝ)+1 := by positivity
    refine ⟨mul_nonneg hn (hW _), ?_⟩
    calc
      w n C ≤ ((n:ℝ)+1) * ∑ i, dist (f n (C.point i)) o :=
        mul_le_mul_of_nonneg_left (width_le_sum o F hW hd (C.move (f n))) hn
      _ ≤ _ := by rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun i _ => hR (C.point i) n)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hb : pricesOfKind mode K A ∈ U.map (fun n => (B n).prices) :=
    Ultrafilter.mem_map.mpr (Eventually.of_forall fun n => ⟨w n, hw n, B n, rfl⟩)
  obtain ⟨_, ⟨V, hV, G, rfl⟩, hl⟩ := (compact_kind mode hA).ultrafilter_le_nhds' _ hb
  change Tendsto (fun n => (B n).prices) U (nhds G.prices) at hl
  refine ⟨V, G, fun C => (hV C).1, fun x y => ?_⟩
  have h := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hl (Config.pair x y)) 2).div_const (Real.log 2)
  have hp : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  simpa only [SpectralFamily.prices, map_ofNat, mul_div_cancel_right₀ _ hp, w, Config.move_pair, hd] using h

end
end ZilberPink.Spectrum.Curvature

/-! ## Interpolation in a rescaled limit -/

namespace ZilberPink.Spectrum.Curvature
open Filter
variable {X : Type*} [PseudoMetricSpace X]

theorem blow_along (o : X) (hb : Busemann X) (hi : Along X) [PseudoMetricSpace (Blow o)]
    (hlim : ∀ x y : Blow o, Tendsto (fun n : ℕ => ((n:ℝ)+1) * dist (x.val n) (y.val n))
      (Ultrafilter.of (atTop : Filter ℕ)) (nhds (dist x y))) : Along (Blow o) := by
  intro x y t ht hu
  choose f hf using fun n => hi (x.val n) (y.val n) t ht hu
  obtain ⟨A, hA⟩ := x.property
  obtain ⟨B, hB⟩ := y.property
  have h (n : ℕ) : ((n:ℝ)+1)*dist (f n) o ≤ (1-t)*A+t*B := by
    have he := hb t ht hu _ _ o o _ o (hf n) (by simp [Splits])
    calc
      _ ≤ ((n:ℝ)+1)*((1-t)*dist (x.val n) o + t*dist (y.val n) o) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = (1-t)*(((n:ℝ)+1)*dist (x.val n) o) + t*(((n:ℝ)+1)*dist (y.val n) o) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hA n) (sub_nonneg.mpr hu))
        (mul_le_mul_of_nonneg_left (hB n) ht)
  let z : Blow o := ⟨f, _, h⟩
  have transfer (u v : Blow o) (r : ℝ) (he : ∀ n, dist (u.val n) (v.val n) = r*dist (x.val n) (y.val n)) :
      dist u v = r*dist x y := by
    refine tendsto_nhds_unique (hlim u v) (((hlim x y).const_mul r).congr' (Eventually.of_forall fun n => ?_))
    dsimp only
    rw [he, mul_left_comm]
  exact ⟨z, transfer x z t (fun n => (hf n).1), transfer z y (1-t) (fun n => (hf n).2)⟩

end ZilberPink.Spectrum.Curvature

/-!
## Rays in the rescaled limit

Separation divided by time is nondecreasing on segments from
a common base point. Compare each limiting separation with the
separation at a fixed positive time, then let that time shrink.
-/

namespace ZilberPink.Spectrum.Curvature
open Filter
noncomputable section
variable {X : Type*} [PseudoMetricSpace X]

private theorem ordered (hb : Busemann X) (hi : Along X) {o x y z : X} {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (hy : Splits s o x y) (hz : Splits t o x z) :
    dist y z = (t-s) * dist o x := by
  rcases hst.eq_or_lt with rfl | hl
  · have h := hb s hs ht _ _ _ _ _ _ hy hz
    simpa using le_antisymm (by simpa using h : dist y z ≤ 0) dist_nonneg
  have hp := hs.trans_lt hl
  obtain ⟨v, hv, hv'⟩ := hi o z (s/t) (div_nonneg hs hp.le) ((div_le_one hp).mpr hst)
  rw [hz.1, ← mul_assoc, div_mul_cancel₀ _ hp.ne'] at hv
  rw [hz.1, ← mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ hp.ne'] at hv'
  have hh : dist v x = (1-s) * dist o x := by
    linarith only [dist_triangle v z x, dist_triangle o v x, hv, hv', hz.2]
  have he := hb s hs (hst.trans ht) o x o x y v hy ⟨hv, hh⟩
  simp only [dist_self, mul_zero, add_zero] at he
  linarith only [he, dist_triangle y v z, dist_triangle v y z, dist_comm y v, hv']

private theorem ratio (hb : Busemann X) (hi : Along X) {o x y a b c d : X} {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : 0 < t) (ht' : t ≤ 1)
    (ha : Splits s o x a) (hb' : Splits s o y b) (hc : Splits t o x c) (hd : Splits t o y d) :
    t * dist a b ≤ s * dist c d := by
  have nest {x a c : X} (ha : Splits s o x a) (hc : Splits t o x c) : Splits (s/t) o c a := by
    rw [Splits, hc.1, ha.1, ordered hb hi hs hst ht' ha hc, ←mul_assoc, ←mul_assoc,
      sub_mul 1 _ t, one_mul, div_mul_cancel₀ _ ht.ne']
    exact ⟨rfl, rfl⟩
  have h := hb (s/t) (div_nonneg hs ht.le) ((div_le_one ht).mpr hst)
    o c o d a b (nest ha hc) (nest hb' hd)
  rw [dist_self, mul_zero, zero_add, div_mul_eq_mul_div, le_div_iff₀ ht, mul_comm] at h
  exact h

private def r (n : ℕ) := (n:ℝ)+1
private theorem r_pos (n : ℕ) : 0 < r n := by unfold r; positivity
private theorem cancel (n : ℕ) (t D : ℝ) : r n * (t / r n * D) = t * D := by
  rw [← mul_assoc, mul_div_cancel₀ _ (r_pos n).ne']

private abbrev U : Filter ℕ := Ultrafilter.of (atTop : Filter ℕ)

private theorem small (t : ℝ) {q : ℝ} (hq : 0 < q) : ∀ᶠ n in U, t / r n ≤ q := by
  obtain ⟨m, hm⟩ := exists_nat_gt (t/q)
  filter_upwards [(eventually_ge_atTop m).filter_mono (Ultrafilter.of_le _)] with n hn
  rw [div_le_iff₀ (r_pos n), mul_comm, ← div_le_iff₀ hq]
  exact hm.le.trans ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one))

private theorem sample (o : X) (hi : Along X) (x : X) (t : ℝ) :
    ∃ a : Blow o, 0 ≤ t → ∀ᶠ n in U, Splits (t/r n) o x (a.val n) := by
  classical
  let f (n : ℕ) := if h : 0 ≤ t/r n ∧ t/r n ≤ 1 then (hi o x _ h.1 h.2).choose else o
  have hf (n : ℕ) (h : 0 ≤ t/r n ∧ t/r n ≤ 1) : Splits (t/r n) o x (f n) := by
    simp only [f, dif_pos h]
    exact (hi o x _ h.1 h.2).choose_spec
  have hl (n : ℕ) : r n * dist (f n) o ≤ max (t * dist o x) 0 := by
    by_cases h : 0 ≤ t/r n ∧ t/r n ≤ 1
    · rw [dist_comm, (hf n h).1, cancel]
      exact le_max_left _ _
    rw [show f n = o from dif_neg h, dist_self, mul_zero]
    exact le_max_right _ _
  refine ⟨⟨f, _, hl⟩, fun ht => ?_⟩
  exact (small t zero_lt_one).mono fun n hn => hf n ⟨div_nonneg ht (r_pos n).le, hn⟩

theorem tangent_rays_lower (o : X) (hb : Busemann X) (hi : Along X) [PseudoMetricSpace (Blow o)]
    (hlim : ∀ x y : Blow o, Tendsto (fun n : ℕ => ((n:ℝ)+1) * dist (x.val n) (y.val n))
      (Ultrafilter.of (atTop : Filter ℕ)) (nhds (dist x y))) :
    ∃ a : X → ℝ → Blow o, (∀ x, Ray (a x) (dist o x)) ∧
      (∀ x y t, 0 ≤ t → dist (a x t) (a y t) = t * dist (a x 1) (a y 1)) ∧
      (∀ x y, dist (a x 1) (a y 1) ≤ dist x y) ∧
      (∀ (x y : X) (c : ℝ), (∀ t ∈ Set.Icc (0:ℝ) 1, ∀ v w, Splits t o x v → Splits t o y w →
        t * c ≤ dist v w) → c ≤ dist (a x 1) (a y 1)) := by
  choose a ha using sample o hi
  change ∀ x y : Blow o, Tendsto (fun n => r n * dist (x.val n) (y.val n)) U (nhds (dist x y)) at hlim
  have speed (x : X) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
      dist (a x s) (a x t) = (t-s) * dist o x := by
    refine tendsto_nhds_unique_of_eventuallyEq (hlim _ _) tendsto_const_nhds ?_
    filter_upwards [ha x s hs, ha x t (hs.trans hst), small t zero_lt_one] with n hy hz ht
    rw [ordered hb hi (div_nonneg hs (r_pos n).le)
      (div_le_div_of_nonneg_right hst (r_pos n).le) ht hy hz, ←sub_div, cancel]
  have fixed (x y : X) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 < t) (ht' : t ≤ 1)
      (z w : X) (hz : Splits t o x z) (hw : Splits t o y w) :
      t * dist (a x s) (a y s) ≤ s * dist z w := by
    refine le_of_tendsto ((hlim _ _).const_mul t) ?_
    filter_upwards [ha x s hs, ha y s hs, small s ht] with n hx hy hn
    have h := mul_le_mul_of_nonneg_left
      (ratio hb hi (div_nonneg hs (r_pos n).le) hn ht ht' hx hy hz hw) (r_pos n).le
    rw [mul_left_comm, cancel] at h
    exact h
  have exchange (x y : X) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 < t) :
      t * dist (a x s) (a y s) ≤ s * dist (a x t) (a y t) := by
    refine ge_of_tendsto ((hlim _ _).const_mul s) ?_
    filter_upwards [ha x t ht.le, ha y t ht.le, small t zero_lt_one] with n hx hy hn
    have h := mul_le_mul_of_nonneg_left (fixed x y s _ hs (div_pos ht (r_pos n)) hn _ _ hx hy)
      (r_pos n).le
    rw [cancel, mul_left_comm (r n)] at h
    exact h
  have bound (x y : X) : dist (a x 1) (a y 1) ≤ dist x y := by
    simpa using fixed x y 1 1 zero_le_one zero_lt_one le_rfl x y (by simp [Splits]) (by simp [Splits])
  refine ⟨a, ?_, ?_, bound, ?_⟩
  · intro x s t hs ht
    rcases le_total s t with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      exact speed x s t hs h
    rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact speed x t s ht h
  · intro x y t ht
    refine le_antisymm (by simpa using exchange x y t 1 ht zero_lt_one) ?_
    rcases ht.eq_or_lt with rfl | ht
    · simp
    simpa using exchange x y 1 t zero_le_one ht
  intro x y c he
  refine ge_of_tendsto (hlim _ _) ?_
  filter_upwards [ha x 1 zero_le_one, ha y 1 zero_le_one, small 1 zero_lt_one] with n hx hy hn
  have h := he _ ⟨div_nonneg zero_le_one (r_pos n).le, hn⟩ _ _ hx hy
  simpa only [cancel, one_mul] using mul_le_mul_of_nonneg_left h (r_pos n).le

theorem tangent_rays (o : X) (hb : Busemann X) (hi : Along X) [PseudoMetricSpace (Blow o)]
    (hlim : ∀ x y : Blow o, Tendsto (fun n : ℕ => ((n:ℝ)+1) * dist (x.val n) (y.val n))
      (Ultrafilter.of (atTop : Filter ℕ)) (nhds (dist x y))) :
    ∃ a : X → ℝ → Blow o, (∀ x, Ray (a x) (dist o x)) ∧
      (∀ x y t, 0 ≤ t → dist (a x t) (a y t) = t * dist (a x 1) (a y 1)) ∧
      (∀ x y, dist (a x 1) (a y 1) ≤ dist x y) ∧
      (∀ x y, dist x y = dist o x + dist o y → dist (a x 1) (a y 1) = dist x y) := by
  obtain ⟨a, h₁, h₂, h₃, h₄⟩ := tangent_rays_lower o hb hi hlim
  refine ⟨a, h₁, h₂, h₃, fun x y he => le_antisymm (h₃ x y) (h₄ x y _ ?_)⟩
  intro t _ v w hv hw
  have h := dist_triangle x v y
  rw [he, dist_comm x v, hv.2] at h
  rw [he]
  linarith only [h, dist_triangle v w y, hw.2]

end
end ZilberPink.Spectrum.Curvature

/-!
## Squared distance along a segment

Each interpolant is a midpoint on a subsegment with one of
the same endpoints. Its defect is at most half the defect at
the other end of that subsegment.
-/

namespace ZilberPink.Spectrum.Curvature
variable {X : Type*} [PseudoMetricSpace X]

theorem square_all (hb : Busemann X) (hi : Along X)
    (hmid : ∀ x y z m : X, Splits (1/2) x y m →
      2*dist z m ^ 2 + dist x y ^ 2 / 2 ≤ dist z x ^ 2 + dist z y ^ 2)
    {x y m : X} (z : X) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (hm : Splits t x y m) :
    dist z m ^ 2 ≤ (1-t)*dist z x ^ 2 + t*dist z y ^ 2 - t*(1-t)*dist x y ^ 2 := by
  let D := fun r v => dist z v ^ 2 - ((1-r)*dist z x ^ 2 + r*dist z y ^ 2 - r*(1-r)*dist x y ^ 2)
  let S := {u : ℝ | ∃ r v, 0 ≤ r ∧ r ≤ 1 ∧ Splits r x y v ∧ D r v = u}
  have hmem : D t m ∈ S := ⟨t, m, ht, hu, hm, rfl⟩
  have hbd : BddAbove S := by
    refine ⟨(dist z x + dist x y)^2 + dist x y ^ 2, ?_⟩
    rintro _ ⟨r, v, hr, hs, hv, rfl⟩
    have he : dist z v ≤ dist z x + dist x y := by
      have h := dist_triangle z x v
      rw [hv.1] at h
      exact h.trans (add_le_add_right (mul_le_of_le_one_left dist_nonneg hs) _)
    have hpos : 0 ≤ (1-r)*dist z x ^ 2 + r*dist z y ^ 2 := by positivity
    have hr' : r*(1-r) ≤ 1 := (mul_le_of_le_one_right hr (sub_le_self 1 hr)).trans hs
    dsimp only [D]
    linarith only [pow_le_pow_left₀ dist_nonneg he 2, hpos,
      mul_le_of_le_one_left (sq_nonneg (dist x y)) hr']
  have hs : sSup S ≤ sSup S / 2 := by
    refine csSup_le ⟨_, hmem⟩ ?_
    rintro _ ⟨r, v, hr, hs, hv, rfl⟩
    have bound (u : ℝ) (w : X) (hu : 0 ≤ u) (hu' : u ≤ 1) (hw : Splits u x y w) :
        D u w ≤ sSup S := le_csSup hbd ⟨u, w, hu, hu', hw, rfl⟩
    rcases le_total (2*r) 1 with hl | hl
    · have h₀ : 0 ≤ 2*r := by positivity
      obtain ⟨w, hw⟩ := hi x y (2*r) h₀ hl
      have he : Splits (1/2) x w v := by
        rw [Splits, hv.1, hw.1, ordered hb hi hr (by linarith) hl hv hw]
        constructor <;> ring
      have h := hmid x w z v he
      rw [hw.1] at h
      have h' := bound _ _ h₀ hl hw
      dsimp only [D] at h' ⊢
      linarith only [h, h']
    have h₀ : 0 ≤ 2*r-1 := by linarith
    have h₁ : 2*r-1 ≤ 1 := by linarith
    obtain ⟨w, hw⟩ := hi x y (2*r-1) h₀ h₁
    have he : Splits (1/2) w y v := by
      rw [Splits, hv.2, hw.2, ordered hb hi h₀ (by linarith) hs hw hv]
      constructor <;> ring
    have h := hmid w y z v he
    rw [hw.2] at h
    have h' := bound _ _ h₀ h₁ hw
    dsimp only [D] at h' ⊢
    linarith only [h, h']
  exact sub_nonpos.mp ((le_csSup hbd hmem).trans (by linarith only [hs]))

end ZilberPink.Spectrum.Curvature
