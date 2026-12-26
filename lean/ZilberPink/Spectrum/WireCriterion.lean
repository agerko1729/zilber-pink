import ZilberPink.Spectrum.Plane
import ZilberPink.Spectrum.Curvature.Projection
import ZilberPink.Spectrum.Duality

/-!
# A strict four-point inequality gives a spectral square

The projection gives rays in a rescaled limit whose separation
is strictly between the difference and the sum of their speeds.
Four points of their sector realize the distances of a square.
-/

namespace ZilberPink.Spectrum.ModularFamily
open SpectralFamily
open Curvature Tensor
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

private theorem of_unit_square {X : Type*} [PseudoMetricSpace X] {W : Config X → ℝ}
    (F : ModularFamily K W) (hW : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
    {p q r s : X} (hpq : dist p q ^2 = 1) (hqr : dist q r ^2 = 1)
    (hrs : dist r s ^2 = 1) (hsp : dist s p ^2 = 1) (hpr : dist p r ^2 = 2)
    (hqs : dist q s ^2 = 2) : SquareTest K := by
  let w : Fin 4 → X := ![p, q, r, s]
  have he (i j) : dist (w i) (w j) = dist (corner i) (corner j) := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    fin_cases i <;> fin_cases j <;>
      norm_num [w, corner, dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, -sq_eq_one_iff] <;>
      first | assumption | rw [dist_comm]; assumption
  let C := Config.of w
  have h₀ := F.pair_le C (hW C) (0:Fin 4) (1:Fin 4)
  rw [hd] at h₀
  change dist (w 0) (w 1) ≤ W C at h₀
  rw [he] at h₀
  exact ⟨F.eval C, W C, F.mono C, (dist_pos.mpr (show (0:ℂ) ≠ 1 from zero_ne_one)).trans_le h₀,
    fun i j => ((F.pair_width C i j).symm.trans (hd _ _)).trans (he i j)⟩

theorem square_of_four {X : Type} [MetricSpace X] {W : Config X → ℝ}
    (F : ModularFamily K W) (hW : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
    (hc : CAT0 X) {a b c d : X}
    (h : max (dist a c + dist b d) (dist a d + dist b c) < dist a b + dist c d) : SquareTest K := by
  have hb := F.busemann hW hd
  obtain ⟨o, x, y, hxy, hp⟩ := projection_of_four hc hb h
  obtain ⟨V, G, hV, hl⟩ := blow_family o F hW hd
  letI := G.pseudo hV
  have he (u v : Blow o) : V (Config.pair u v) = dist u v := rfl
  obtain ⟨u, v, c, hu, hv, hs, hc₀, hlo, hhi⟩ := projection_rays hc hb o x y hp hl
  have hx : 0 < dist o x := dist_pos.mpr (by intro e; simp [e] at hxy)
  have hy : 0 < dist o y := dist_pos.mpr (by intro e; simp [e, dist_comm] at hxy)
  have hd' : |dist o x - dist o y| < c := by
    apply (sq_lt_sq₀ (abs_nonneg _) hc₀).mp
    rw [sq_abs]
    linarith only [hlo, mul_pos hx hy]
  obtain ⟨p, q, r, s, hpq, hqr, hrs, hsp, hpr, hqs⟩ :=
    sector_square (G.busemann hV he) (blow_along o hb hc.1.along hl) (G.crosses hV he)
      u v _ _ c hu hv hs hd' (hhi.trans_lt hxy)
  exact of_unit_square G hV he hpq hqr hrs hsp hpr hqs

end
end ZilberPink.Spectrum.ModularFamily

/-!
## Comparing two pairs of wires

The target joins opposite corners. Each of the two summands
of the supply joins adjacent corners. Each edge carries five
bits. The comparison uses the blocked order.
-/

namespace ZilberPink.Spectrum
open Tensor
noncomputable section
variable (K : Type*) [Field K]
local notation "T" => Tensor (Fin 4) K

def bundle (a b c d : Fin 4) : T := (wire a b * wire c d)^5

def across : T := bundle K 0 2 1 3

def around : T := bundle K 0 1 2 3 + bundle K 0 3 2 1

variable {K} [NumberField K] (f : Tensor (Fin 4) K →+* ℝ) (hf : MonotoneMap blocked f)
include hf

private theorem wire_pos (a b : Fin 4) : 0 < f (wire a b) :=
  zero_lt_one.trans_le (by simpa using hf _ _ (blocked_of_le (one_le_wire a b)))

theorem bundle_pos (a b c d : Fin 4) : 0 < f (bundle K a b c d) := by
  rw [bundle, map_pow, map_mul]
  exact pow_pos (mul_pos (wire_pos f hf a b) (wire_pos f hf c d)) _

theorem log_bundle (a b c d : Fin 4) :
    Real.log (f (bundle K a b c d)) =
      (5 * Real.log 2) * (wireDist f a b + wireDist f c d) := by
  rw [bundle, map_pow, map_mul, Real.log_pow,
    Real.log_mul (wire_pos f hf a b).ne' (wire_pos f hf c d).ne', wireDist, wireDist]
  field_simp
  ring

theorem four_strict (h : f (around K) < f (across K)) :
    max (wireDist f 0 1 + wireDist f 2 3) (wireDist f 0 3 + wireDist f 2 1) <
      wireDist f 0 2 + wireDist f 1 3 := by
  rw [around, across, map_add] at h
  have he (a b c d) (hl : f (bundle K a b c d) < f (bundle K 0 2 1 3)) :
      wireDist f a b + wireDist f c d < wireDist f 0 2 + wireDist f 1 3 := by
    have ht := Real.log_lt_log (bundle_pos f hf a b c d) hl
    rw [log_bundle f hf, log_bundle f hf] at ht
    exact lt_of_mul_lt_mul_left ht (by positivity)
  exact max_lt (he _ _ _ _ (lt_trans (lt_add_of_pos_right _ (bundle_pos f hf 0 3 2 1)) h))
    (he _ _ _ _ (lt_trans (lt_add_of_pos_left _ (bundle_pos f hf 0 1 2 3)) h))

variable (r : ℝ) (hr : 0 < r)
  (he : ∀ i j, r * wireDist f i j = dist (corner i) (corner j))
include hr he

private theorem square_scale : r < 4 := by
  have hu := Tensor.one_le_sum_wireDist f (fun _ _ h => hf _ _ (blocked_of_le h)) 0
  have hh := mul_le_mul_of_nonneg_left hu hr.le
  simp only [mul_one, mul_add, he, Fin.sum_univ_four, dist_self, zero_add] at hh
  have h₁ : dist (corner 1) (corner 0) = 1 := by simp [corner]
  have h₂ : dist (corner 2) (corner 0) ^ 2 = 2 := by
    change dist (1+Complex.I) 0 ^ 2 = _
    norm_num [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
  have h₃ : dist (corner 3) (corner 0) = 1 := by change dist Complex.I 0 = 1; simp
  rw [h₁, h₃] at hh
  nlinarith only [h₂, hh]

omit hf hr he in
private theorem corner_estimates :
    14/5 < dist (corner 0) (corner 2) + dist (corner 1) (corner 3) ∧
    dist (corner 0) (corner 1) + dist (corner 2) (corner 3) = 2 ∧
    dist (corner 0) (corner 3) + dist (corner 2) (corner 1) = 2 := by
  have h (x y : ℂ) (hh : dist x y ^2=2) : 7/5 < dist x y := by
    nlinarith only [hh, show 0 ≤ dist x y from dist_nonneg]
  change 14/5 < dist (0:ℂ) (1+Complex.I) + dist 1 Complex.I ∧
    dist (0:ℂ) 1 + dist (1+Complex.I) Complex.I = 2 ∧
    dist 0 Complex.I + dist (1+Complex.I) 1 = 2
  have h₁ := h 0 (1+Complex.I) (by norm_num [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply])
  have h₂ := h 1 Complex.I (by norm_num [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply])
  exact ⟨by linarith, by norm_num [dist_eq_norm], by norm_num [dist_eq_norm]⟩

theorem square_separates : f (around K) < f (across K) := by
  have hg := square_scale f hf r hr he
  obtain ⟨hx, hy, hz⟩ := corner_estimates
  have cost (a b c d : Fin 4)
      (h : dist (corner a) (corner b) + dist (corner c) (corner d) = 2) :
      2 * f (bundle K a b c d) < f (bundle K 0 2 1 3) := by
    have hg' : 1+5*(wireDist f a b + wireDist f c d) <
        5*(wireDist f 0 2 + wireDist f 1 3) := by
      apply lt_of_mul_lt_mul_left _ hr.le
      linarith only [hg, hx, h, he a b, he c d, he 0 2, he 1 3]
    have hv := mul_lt_mul_of_pos_left hg' (Real.log_pos (by norm_num : (1:ℝ) < 2))
    have hl := bundle_pos f hf a b c d
    by_contra! hn
    have hh := Real.log_le_log (bundle_pos f hf 0 2 1 3) hn
    rw [Real.log_mul (by norm_num) hl.ne', log_bundle f hf, log_bundle f hf] at hh
    linarith only [hh, hv]
  rw [around, across, map_add]
  linarith only [cost _ _ _ _ hy, cost _ _ _ _ hz]

end
end ZilberPink.Spectrum

/-!
## A single blocked comparison tests existence of the modular plane

Exclusion of the comparison gives a spectral point whose
wire distances violate the four-point condition for a tree.
A Euclidean square appears in a rescaled limit near a nearest
point. The reverse direction uses the normalized distances
on the square itself.
-/

namespace ZilberPink.Spectrum
open Tensor Curvature
noncomputable section
variable (K : Type*) [Field K] [NumberField K]

theorem square_iff_comparison_fails : SquareTest K ↔ ¬ blocked (across K) (around K) := by
  classical
  constructor
  · rintro ⟨f, r, hf, hr, he⟩ hc
    exact (square_separates f hf r hr he).not_ge (hf _ _ hc)
  intro h
  rw [blocked_iff] at h
  push Not at h
  obtain ⟨f, hf, hl⟩ := h
  obtain ⟨X, m, c, W, F, i, hW, hd, _, _, he, hg⟩ := complete_extension (mode := .modular) f hf
  letI := m
  letI := c
  have hn := fun C => (hW C).1
  refine ModularFamily.square_of_four F hn hd (F.cat0 hn hd hg) (a := i 0) (b := i 2) (c := i 1) (d := i 3) ?_
  simp only [he]
  exact four_strict f hf hl

/-- The tensor data are fixed. The blocked predicate still
quantifies over unbounded powers, precision and seed partitions. -/
theorem plane_iff_comparison_fails : HasPlane K ↔ ¬ blocked (across K) (around K) :=
  (plane_iff_square K).trans (square_iff_comparison_fails K)

end
end ZilberPink.Spectrum
