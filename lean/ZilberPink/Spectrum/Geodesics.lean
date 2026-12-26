import ZilberPink.Spectrum.Homogeneity
import Mathlib.Topology.MetricSpace.Completion
import ZilberPink.Spectrum.Segments

/-! # The pseudometric supplied by a spectral family -/

namespace ZilberPink.Spectrum.SpectralFamily
open Tensor
noncomputable section
variable {mode : OrderKind}
variable {X K : Type*} [Field K] [NumberField K] {W : Config X → ℝ}
  (F : SpectralFamily K mode W) (hW : ∀ C, 0 ≤ W C)
include F hW

private theorem pair_laws (a b c : X) :
    W (Config.pair a a) = 0 ∧ W (Config.pair a b) = W (Config.pair b a) ∧
      W (Config.pair a c) ≤ W (Config.pair a b) + W (Config.pair b c) := by
  let C := Config.of (![a, b, c] : Fin 3 → X)
  have h := wireDist_laws (F.eval C) (fun _ _ h => F.mono C _ _ (mode.of_le h))
    (0:Fin 3) (1:Fin 3) (2:Fin 3)
  let d := fun i j : Fin 3 => W (Config.pair (C.point i) (C.point j))
  have he (i j : Fin 3) : d i j = W C * wireDist (F.eval C) i j := F.pair_width C i j
  change d 0 0 = 0 ∧ d 0 1 = d 1 0 ∧ d 0 2 ≤ d 0 1 + d 1 2
  simp only [he]
  refine ⟨by rw [h.2.1, mul_zero], by rw [h.2.2.1], ?_⟩
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left h.2.2.2 (hW C)

@[reducible] def pseudo : PseudoMetricSpace X where
  dist a b := W (Config.pair a b)
  dist_self a := (F.pair_laws hW a a a).1
  dist_comm a b := (F.pair_laws hW a b a).2.1
  dist_triangle a b c := (F.pair_laws hW a b c).2.2

variable [PseudoMetricSpace X] (hd : ∀ a b, W (Config.pair a b) = dist a b)
include hd

/-- Distances between simultaneous interpolants are bounded by
the corresponding interpolation of the endpoint distances. -/
theorem dist_convex (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) {a b c d y z : X}
    (h₁ : dist a y = t * dist a b) (h₂ : dist y b = (1-t) * dist a b)
    (h₃ : dist c z = t * dist c d) (h₄ : dist z d = (1-t) * dist c d) :
    dist y z ≤ (1-t) * dist a c + t * dist b d := by
  let p := fun (x y : X) (i : Bool) => if i then y else x
  have hl := F.joint_convex hW t ht ht' (2 : Tensor Bool K) (p a c) (p b d) (p y z)
    (by simp only [hd]; rintro (_|_); exact h₁; exact h₃)
    (by simp only [hd]; rintro (_|_); exact h₂; exact h₄)
  have he (u v : X) : F.prices (Config.of (p u v)) 2 = dist u v * Real.log 2 := by
    change W (Config.pair u v) * Real.log (F.eval (Config.pair u v) 2) = _
    rw [hd, map_ofNat]
  rw [he, he, he, ← mul_assoc, ← mul_assoc, ← add_mul] at hl
  exact le_of_mul_le_mul_right hl (Real.log_pos (by norm_num))

end
end ZilberPink.Spectrum.SpectralFamily

/-!
## Segments in the metric completion

Simultaneous convexity forces any two interpolants at the same
fraction to have distance zero. Interpolating on a subsegment
thus determines distances along the whole segment. For each fixed
fraction the interpolation is nonexpansive in its pair of endpoints.
-/

namespace ZilberPink.Spectrum.SpectralFamily
open UniformSpace Set
noncomputable section
variable {mode : OrderKind}
variable {X K : Type*} [PseudoMetricSpace X] [Field K] [NumberField K] {W : Config X → ℝ}
  (F : SpectralFamily K mode W) (hW : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
  (hi : ∀ (a b : X) (t : ℝ), 0 ≤ t → t ≤ 1 →
    ∃ c, dist a c = t * dist a b ∧ dist c b = (1-t) * dist a b)
include F hW hd hi

private theorem dist_ordered {a b y z : X} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (hy : dist a y = s * dist a b) (hy' : dist y b = (1-s) * dist a b)
    (hz : dist a z = t * dist a b) (hz' : dist z b = (1-t) * dist a b) :
    dist y z = (t-s) * dist a b := by
  rcases hst.eq_or_lt with rfl | hl
  · have h := F.dist_convex hW hd s hs ht hy hy' hz hz'
    simpa using le_antisymm (by simpa using h : dist y z ≤ 0) dist_nonneg
  have hp := hs.trans_lt hl
  obtain ⟨v, hv, hv'⟩ := hi a z (s/t) (div_nonneg hs hp.le) ((div_le_one hp).mpr hst)
  rw [hz, ← mul_assoc, div_mul_cancel₀ _ hp.ne'] at hv
  rw [hz, ← mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ hp.ne'] at hv'
  have hb : dist v b = (1-s) * dist a b := by
    have hu := dist_triangle v z b
    have hl := dist_triangle a v b
    rw [hv', hz'] at hu
    rw [hv] at hl
    linarith only [hu, hl]
  have he := F.dist_convex hW hd s hs (hst.trans ht) hy hy' hv hb
  simp only [dist_self, mul_zero, add_zero] at he
  have h₁ := dist_triangle y v z
  have h₂ := dist_triangle v y z
  rw [dist_comm v y] at h₂
  linarith only [he, h₁, h₂, hv']

theorem dist_interpolants {a b y z : X} {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
    (hy : dist a y = s * dist a b) (hy' : dist y b = (1-s) * dist a b)
    (hz : dist a z = t * dist a b) (hz' : dist z b = (1-t) * dist a b) :
    dist y z = |s-t| * dist a b := by
  rcases le_total s t with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact F.dist_ordered hW hd hi hs.1 h ht.2 hy hy' hz hz'
  rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr h)]
  exact F.dist_ordered hW hd hi ht.1 h hs.2 hz hz' hy hy'

omit hi in
private theorem uniform_interpolant (f : X → X → X) {t : ℝ} (ht : t ∈ Icc 0 1)
    (h : ∀ a b, dist a (f a b) = t * dist a b ∧ dist (f a b) b = (1-t) * dist a b) :
    UniformContinuous₂ f := by
  apply LipschitzWith.uniformContinuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  rintro ⟨a, b⟩ ⟨c, d⟩
  have hh := F.dist_convex hW hd t ht.1 ht.2 (h a b).1 (h a b).2 (h c d).1 (h c d).2
  let m := max (dist a c) (dist b d)
  change dist (f a b) (f c d) ≤ (1:ℝ) * m
  refine hh.trans ?_
  have hl : (1-t) * dist a c ≤ (1-t) * m :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr ht.2)
  have hr : t * dist b d ≤ t * m := mul_le_mul_of_nonneg_left (le_max_right _ _) ht.1
  linarith only [hl, hr]

/-- Interpolation at all fractions gives constant-speed segments
between arbitrary points of the separated completion. -/
theorem geodesic_completion (x y : Completion X) :
    ∃ g : ℝ → Completion X, g 0 = x ∧ g 1 = y ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, dist (g s) (g t) = |s-t| * dist x y := by
  classical
  let f (t : ℝ) (a b : X) := if ht : t ∈ Icc 0 1 then (hi a b t ht.1 ht.2).choose else a
  have hf (t : ℝ) (ht : t ∈ Icc 0 1) (a b : X) :
      dist a (f t a b) = t * dist a b ∧ dist (f t a b) b = (1-t) * dist a b := by
    simp only [f, dif_pos ht]
    exact (hi a b t ht.1 ht.2).choose_spec
  let k (t : ℝ) := Completion.map₂ (f t)
  have hc (t : ℝ) : Continuous (fun z : Completion X × Completion X => k t z.1 z.2) :=
    Completion.continuous_map₂ continuous_fst continuous_snd
  have he (t : ℝ) (ht : t ∈ Icc 0 1) (a b : X) : k t a b = ↑(f t a b) :=
    Completion.map₂_coe_coe a b _ (F.uniform_interpolant hW hd (f t) ht (hf t ht))
  refine ⟨fun t => k t x y, ?_, ?_, fun s hs t ht => ?_⟩
  · refine Completion.induction_on₂ x y (isClosed_eq (hc 0) continuous_fst) fun a b => ?_
    change k 0 a b = ↑a
    rw [he 0 (by simp), ← dist_eq_zero, Completion.dist_eq, dist_comm, (hf 0 (by simp) a b).1, zero_mul]
  · refine Completion.induction_on₂ x y (isClosed_eq (hc 1) continuous_snd) fun a b => ?_
    change k 1 a b = ↑b
    rw [he 1 (by simp), ← dist_eq_zero, Completion.dist_eq, (hf 1 (by simp) a b).2, sub_self, zero_mul]
  refine Completion.induction_on₂ x y (isClosed_eq ((hc s).dist (hc t))
    (continuous_const.mul (continuous_fst.dist continuous_snd))) fun a b => ?_
  change dist (k s a b) (k t a b) = _ * dist (a : Completion X) (b : Completion X)
  rw [he s hs, he t ht, Completion.dist_eq, Completion.dist_eq]
  exact F.dist_interpolants hW hd hi hs ht (hf s hs a b).1 (hf s hs a b).2
    (hf t ht a b).1 (hf t ht a b).2

end
end ZilberPink.Spectrum.SpectralFamily

/-!
## Complete geodesic extension of a spectral point

The original list has width one. Its actual semiring homomorphism
is preserved, including at zero. Labels at distance zero can coalesce.
-/

namespace ZilberPink.Spectrum.Tensor
noncomputable section
variable {mode : OrderKind}
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [Field K] [NumberField K] (f : Tensor ι K →+* ℝ) (hf : MonotoneMap mode.rel f)
include hf

open UniformSpace

private theorem recover {X : Type} {W : Config X → ℝ} (F : SpectralFamily K mode W)
    (i : ι → X) (h : ∀ x, F.prices (Config.of i) x = Real.log (f x)) :
    W (Config.of i) = 1 ∧ F.eval (Config.of i) = f := by
  let C := Config.of i
  have hu : W C = 1 := by
    have h₂ := h 2
    rw [SpectralFamily.prices, map_ofNat, map_ofNat] at h₂
    exact mul_right_cancel₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne' (h₂.trans (one_mul _).symm)
  refine ⟨hu, DFunLike.ext _ _ fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have pos (g : Tensor ι K →+* ℝ) (hg : MonotoneMap mode.rel g) : 0 < g x :=
    zero_lt_one.trans_le (by simpa using hg _ _ (mode.bounded.one hx))
  have hl := h x
  rw [SpectralFamily.prices, hu, one_mul] at hl
  exact Real.log_injOn_pos (pos _ (F.mono C)) (pos f hf) hl

/-- The complete metric space carries a family of the same order on all finite
lists. The original spectral point is recovered on its image list. -/
theorem complete_extension :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteSpace X)
      (W : Config X → ℝ) (G : SpectralFamily K mode W) (i : ι → X),
      (∀ C, W C ∈ Set.Icc 0 1) ∧ (∀ a b, W (Config.pair a b) = dist a b) ∧
      W (Config.of i) = 1 ∧ G.eval (Config.of i) = f ∧
      (∀ a b, dist (i a) (i b) = wireDist f a b) ∧
      ∀ x y : X, ∃ g : ℝ → X, g 0 = x ∧ g 1 = y ∧
        ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, dist (g s) (g t) = |s-t| * dist x y := by
  obtain ⟨W, F, hW, he, hs⟩ := segment_family f hf
  have hn := fun C => (hW C).1
  letI := F.pseudo hn
  have hd (a b) : W (Config.pair a b) = dist a b := rfl
  have hi (a b : Expr ι) (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
      ∃ c, dist a c = t * dist a b ∧ dist c b = (1-t) * dist a b :=
    ⟨.along a b ⟨t, h₀, h₁⟩, hs a b ⟨t, h₀, h₁⟩⟩
  obtain ⟨V, G, hV, hd', hp⟩ := F.completion hW hd
  let i : ι → Completion (Expr ι) := (↑) ∘ Expr.original
  obtain ⟨hu, hv⟩ := recover f hf G i (fun x => (hp (Config.of Expr.original) x).trans (he x))
  refine ⟨Completion (Expr ι), inferInstance, inferInstance, V, G, i, hV, hd', hu, hv, ?_,
    F.geodesic_completion hn hd hi⟩
  intro a b
  have h := G.pair_width (Config.of i) a b
  rw [hu, hv, one_mul, hd'] at h
  exact h

end
end ZilberPink.Spectrum.Tensor
