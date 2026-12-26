import ZilberPink.Spectrum.Geodesics
import ZilberPink.Spectrum.Curvature.Rays
import Mathlib.Tactic.Linarith

/-!
# Complete geodesic extension of a finite family

Use the spectral point of the list of all sites. Its extension
has unit width on that list, so multiply both its widths and its
metric by the original width. This leaves the uniformity unchanged.
-/

namespace ZilberPink.Spectrum
noncomputable section
variable {mode : OrderKind}

private abbrev rescale (Y : Type*) [MetricSpace Y] {r : ℝ} (hr : 0 < r) : MetricSpace Y where
  dist x y := r * dist x y
  dist_self x := by rw [dist_self, mul_zero]
  dist_comm x y := by rw [dist_comm x y]
  dist_triangle x y z := by rw [←mul_add]; exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) hr.le
  eq_of_dist_eq_zero h := eq_of_dist_eq_zero ((mul_eq_zero.mp h).resolve_left hr.ne')
  toUniformSpace := inferInstance
  uniformity_dist := uniformity_dist_of_mem_uniformity (U := uniformity Y) 0 (fun x y : Y => r * dist x y) (by
    intro s
    rw [Metric.mem_uniformity_dist]
    constructor
    · rintro ⟨e, he, h⟩
      exact ⟨r*e, mul_pos hr he, fun h' => h (lt_of_mul_lt_mul_left h' hr.le)⟩
    rintro ⟨e, he, h⟩
    exact ⟨e/r, div_pos he hr, fun _ _ h' => h ((lt_div_iff₀' hr).mp h')⟩)

namespace SpectralFamily
variable {X : Type} [MetricSpace X] [Fintype X] [DecidableEq X] {K : Type*} [Field K] [NumberField K]
  {W : Config X → ℝ} (F : SpectralFamily K mode W)

theorem finite_extension (hW : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompleteSpace Y)
      (V : Config Y → ℝ) (G : SpectralFamily K mode V) (i : X → Y),
      (∀ C, 0 ≤ V C) ∧ (∀ a b, V (Config.pair a b) = dist a b) ∧
      Isometry i ∧ (∀ C x, G.prices (C.move i) x = F.prices C x) ∧
      ∀ x y : Y, ∃ g : ℝ → Y, g 0 = x ∧ g 1 = y ∧
        ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, dist (g s) (g t) = |s-t| * dist x y := by
  rcases subsingleton_or_nontrivial X with hs | hs
  · refine ⟨X, inferInstance, inferInstance, W, F, id, hW, hd, isometry_id, fun _ _ => rfl, ?_⟩
    intro x y
    have he := Subsingleton.elim x y
    subst y
    exact ⟨fun _ => x, rfl, rfl, by simp⟩
  let C := Config.of (id : X → X)
  have hr : 0 < W C := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    have h := F.pair_le C (hW C) x y
    rw [hd] at h
    exact (dist_pos.mpr hxy).trans_le h
  obtain ⟨Y, dY, hY, V, G, i, hV, hpair, hone, hf, hdist, hgeo⟩ :=
    Tensor.complete_extension (F.eval C) (F.mono C)
  refine ⟨Y, rescale Y hr, hY, fun D => W C * V D, SpectralFamily.scale G (W C), i,
    fun D => mul_nonneg hr.le (hV D).1, fun a b => congrArg (W C * ·) (hpair a b), ?_, ?_, ?_⟩
  · have he (a b : X) : W C * dist (i a) (i b) = dist a b := by
      rw [hdist, ←F.pair_width C, hd]
      rfl
    letI : MetricSpace Y := rescale Y hr
    exact Isometry.of_dist_eq he
  · intro D x
    have h := G.compatible (D.move i) (Config.of i) D.point rfl x
    rw [hone, hf, one_mul] at h
    change W C * V (D.move i) * Real.log (G.eval (D.move i) x) = _
    rw [mul_assoc, h]
    exact (F.compatible D C D.point rfl x).symm
  intro x y
  obtain ⟨g, h₀, h₁, hg⟩ := hgeo x y
  refine ⟨g, h₀, h₁, fun s hs t ht => ?_⟩
  change W C * dist (g s) (g t) = |s-t| * (W C * dist x y)
  rw [hg s hs t ht, mul_left_comm]

end SpectralFamily
end
end ZilberPink.Spectrum

/-!
## A triangle estimate for opposite rays

Evaluate the triangle inequality at arbitrarily large integer
multiples and square it. The quadratic terms cancel.
-/

namespace ZilberPink.Spectrum.Curvature
noncomputable section

theorem midpoint_of_rays (L B u v : ℝ) (hl : 0 ≤ L)
    (h : ∀ n : ℕ, ∃ a b : ℝ, (n:ℝ)*L ≤ a+b ∧
      a^2 ≤ ((n:ℝ)^2-n)*(L/2)^2 + (1-n)*B^2 + n*u^2 ∧
      b^2 ≤ ((n:ℝ)^2-n)*(L/2)^2 + (1-n)*B^2 + n*v^2) :
    2*B^2 + L^2/2 ≤ u^2 + v^2 := by
  by_contra! hc
  have hp := sub_pos.mpr hc
  obtain ⟨n, hn⟩ := exists_nat_gt (2*B^2 / (2*B^2 + L^2/2 - (u^2+v^2)))
  rw [div_lt_iff₀ hp] at hn
  obtain ⟨a, b, hab, ha, hb⟩ := h n
  have hs := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg n) hl) hab 2
  linarith only [hs, ha, hb, hn, sq_nonneg (a-b)]

end
end ZilberPink.Spectrum.Curvature

/-!
## Nonpositive curvature for tensor prices

Take the limit of the rescaled configurations at the midpoint.
Its opposite rays keep their original separation. Comparison with
the third ray gives the squared midpoint inequality. Convexity of
distance then extends the inequality to the entire segment.
-/

namespace ZilberPink.Spectrum.SpectralFamily
open Curvature
noncomputable section
variable {mode : OrderKind}
variable {X K : Type*} [PseudoMetricSpace X] [Field K] [NumberField K] {W : Config X → ℝ}
  (F : SpectralFamily K mode W) (hW : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
include F hW hd

theorem busemann : Busemann X :=
  fun t ht hu _ _ _ _ _ _ h h' => F.dist_convex hW hd t ht hu h.1 h.2 h'.1 h'.2

theorem squared_midpoint (hi : Along X) (x y z m : X) (hm : Splits (1/2) x y m) :
    2*dist z m ^2 + dist x y ^2 / 2 ≤ dist z x ^2 + dist z y ^2 := by
  have h₁ : dist m x = dist x y / 2 := by rw [dist_comm, hm.1]; ring
  have h₂ : dist m y = dist x y / 2 := by rw [hm.2]; ring
  obtain ⟨V, G, hV, hl⟩ := blow_family m F hW hd
  letI := G.pseudo hV
  have he (u v : Blow m) : V (Config.pair u v) = dist u v := rfl
  have hb := F.busemann hW hd
  have hg := blow_along m hb hi hl
  obtain ⟨a, ha, hr, hu, heq⟩ := tangent_rays m hb hi hl
  have eq := heq x y (by rw [h₁, h₂]; ring)
  rw [dist_comm z m, dist_comm z x, dist_comm z y]
  apply midpoint_of_rays _ _ _ _ dist_nonneg
  intro n
  have h (w : X) (hw : dist m w = dist x y / 2) :
      dist (a w n) (a z 1)^2 ≤ ((n:ℝ)^2-n)*(dist x y / 2)^2 +
        (1-n)*dist m z ^2 + n*dist w z ^2 := by
    rw [ray_law (G.busemann hV he) hg (G.crosses hV he) (ha w) (ha z) (hr w z) n, hw]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ dist_nonneg (hu w z) 2) (Nat.cast_nonneg n)) _
  refine ⟨_, _, ?_, h x h₁, h y h₂⟩
  rw [← eq, ← hr x y n (Nat.cast_nonneg n), dist_comm (a y n) (a z 1)]
  exact dist_triangle _ _ _

/-- The CAT(0) bound in squared-distance form, for every interpolant. -/
theorem squared_convexity (hi : Along X) {x y m : X} (z : X) {t : ℝ}
    (ht : 0 ≤ t) (hu : t ≤ 1) (hm : Splits t x y m) :
    dist z m ^2 ≤ (1-t)*dist z x ^2 + t*dist z y ^2 - t*(1-t)*dist x y ^2 :=
  square_all (F.busemann hW hd) hi (F.squared_midpoint hW hd hi) z ht hu hm

/-- Comparison between points on two sides of a geodesic triangle. -/
theorem compare_sides (hi : Along X) {x y z p q : X} {s t : ℝ}
    (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    (hp : Splits s x y p) (hq : Splits t x z q) :
    dist p q ^2 ≤ s*t*dist y z ^2 + s*(s-t)*dist x y ^2 + t*(t-s)*dist x z ^2 := by
  have h₁ := F.squared_convexity hW hd hi p ht.1 ht.2 hq
  have h₂ := F.squared_convexity hW hd hi z hs.1 hs.2 hp
  rw [dist_comm p x, hp.1, dist_comm p z] at h₁
  rw [dist_comm z x, dist_comm z y] at h₂
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ ht.1]

end
end ZilberPink.Spectrum.SpectralFamily

/-!
## Finite spectral spaces embed with their prices

This is the finite-extension clause of OpenAI, *Adelic
comparison for tensors and Hodge filtrations*, Lemma A.5.
The extension is complete and has constant-speed geodesics.
Their squared distances satisfy the CAT(0) inequality.
-/

namespace ZilberPink.Spectrum
open Curvature
noncomputable section
variable {mode : OrderKind}
variable {X : Type} [MetricSpace X]

def Curvature.Geodesic (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ g : ℝ → X, g 0 = x ∧ g 1 = y ∧
    ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, dist (g s) (g t) = |s-t| * dist x y

theorem Curvature.Geodesic.along (h : Geodesic X) : Along X := by
  intro x y t ht hu
  obtain ⟨g, hg, he, hh⟩ := h x y
  refine ⟨g t, ?_, ?_⟩
  · simpa [hg, abs_of_nonneg ht] using hh 0 (by simp) t ⟨ht, hu⟩
  simpa [he, abs_of_nonpos (sub_nonpos.mpr hu)] using hh t ⟨ht, hu⟩ 1 (by simp)

/-- Geodesicity and the squared-distance formulation of CAT(0). -/
def Curvature.CAT0 (X : Type*) [MetricSpace X] : Prop :=
  Geodesic X ∧ ∀ (x y z m : X) (t : ℝ), t ∈ Set.Icc 0 1 → Splits t x y m →
    dist z m ^2 ≤ (1-t)*dist z x ^2 + t*dist z y ^2 - t*(1-t)*dist x y ^2

variable {K : Type*} [Field K] [NumberField K] {W : Config X → ℝ} (F : SpectralFamily K mode W)
  (hW : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
include F hW hd

theorem SpectralFamily.cat0 (h : Geodesic X) : CAT0 X :=
  ⟨h, fun _ _ z _ _ ht hm => F.squared_convexity hW hd h.along z ht.1 ht.2 hm⟩

/-- Comparison with any Euclidean triangle having the same side
lengths, including a degenerate one. -/
theorem SpectralFamily.compare_triangle (h : Geodesic X) {x y z p q : X}
    {s t : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    (hp : Splits s x y p) (hq : Splits t x z q) (a b c : ℂ)
    (h₁ : dist x y = dist a b) (h₂ : dist x z = dist a c) (h₃ : dist y z = dist b c) :
    dist p q ≤ dist ((1-s) • a + s • b) ((1-t) • a + t • c) := by
  have hu := F.compare_sides hW hd h.along hs ht hp hq
  rw [h₁, h₂, h₃] at hu
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  refine hu.trans_eq ?_
  simp only [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

/-- Finite spaces embed isometrically, preserving the prices
on every original configuration. -/
theorem SpectralFamily.hadamard_extension [Fintype X] [DecidableEq X] :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompleteSpace Y)
      (V : Config Y → ℝ) (G : SpectralFamily K mode V) (i : X → Y),
      (∀ C, 0 ≤ V C) ∧ (∀ a b, V (Config.pair a b) = dist a b) ∧
      Isometry i ∧ (∀ C x, G.prices (C.move i) x = F.prices C x) ∧ CAT0 Y := by
  obtain ⟨Y, m, c, V, G, i, hV, he, hi, hp, hg⟩ := F.finite_extension hW hd
  letI := m
  letI := c
  exact ⟨Y, m, c, V, G, i, hV, he, hi, hp, G.cat0 hV he hg⟩

end
end ZilberPink.Spectrum
