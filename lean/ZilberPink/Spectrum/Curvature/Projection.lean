import ZilberPink.Spectrum.Hadamard
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Projection onto a segment from a strict four-point inequality

If the projection of each of the two remaining points gave
equality in the triangle inequality at both ends, the order
of the projections would rule out the strict inequality.
-/

namespace ZilberPink.Spectrum.Curvature
open Set
variable {X : Type} [MetricSpace X]

theorem projection_of_four (hc : CAT0 X) (hb : Busemann X) {a b c d : X}
    (h : max (dist a c + dist b d) (dist a d + dist b c) < dist a b + dist c d) :
    ∃ o x y : X, dist x y < dist o x + dist o y ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ v, Splits t o x v → dist o y ≤ dist v y := by
  by_contra hn
  obtain ⟨g, h₀, h₁, hg⟩ := hc.1 a b
  have hl : LipschitzOnWith (nndist a b) g (Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    rw [hg s hs t ht, coe_nndist, Real.dist_eq, mul_comm]
  have inside {r s t : ℝ} (hr : r ∈ Icc 0 1) (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
      {v : X} (hv : Splits t (g r) (g s) v) : ∃ u ∈ Icc (0:ℝ) 1, g u = v := by
    let u := (1-t)*r+t*s
    have hu : u ∈ Icc 0 1 := by
      refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hr.1) (mul_nonneg ht.1 hs.1), ?_⟩
      dsimp only [u]
      linarith only [mul_le_mul_of_nonneg_left hr.2 (sub_nonneg.mpr ht.2),
        mul_le_mul_of_nonneg_left hs.2 ht.1]
    have hu' : Splits t (g r) (g s) (g u) := by
      rw [Splits, hg r hr u hu, hg u hu s hs, hg r hr s hs,
        show r-u = t*(r-s) by unfold u; ring, show u-s = (1-t)*(r-s) by unfold u; ring,
        abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      constructor <;> ring
    have he := hb t ht.1 ht.2 _ _ _ _ _ _ hu' hv
    simp only [dist_self, mul_zero, add_zero] at he
    exact ⟨u, hu, dist_eq_zero.mp (le_antisymm he dist_nonneg)⟩
  have foot (y : X) : ∃ r ∈ Icc (0:ℝ) 1,
      dist a y = r*dist a b + dist (g r) y ∧ dist b y = (1-r)*dist a b + dist (g r) y := by
    have hy : ContinuousOn (fun t => dist (g t) y) (Icc 0 1) :=
      (show Continuous (fun x => dist x y) from continuous_id.dist continuous_const).comp_continuousOn hl.continuousOn
    obtain ⟨r, hr, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, by simp⟩ hy
    have he (s : ℝ) (hs : s ∈ Icc 0 1) : dist (g s) y = |r-s| * dist a b + dist (g r) y := by
      rw [←hg r hr s hs]
      refine le_antisymm (by rw [dist_comm (g r) (g s)]; exact dist_triangle _ _ _) (le_of_not_gt fun h' => ?_)
      refine hn ⟨g r, g s, y, h', fun t ht v hv => ?_⟩
      obtain ⟨u, hu, rfl⟩ := inside hr hs ht hv
      exact hmin hu
    refine ⟨r, hr, ?_, ?_⟩
    · simpa [h₀, abs_of_nonneg hr.1] using he 0 (by simp)
    simpa [h₁, abs_of_nonpos (sub_nonpos.mpr hr.2)] using he 1 (by simp)
  obtain ⟨r, hr, hac, hbc⟩ := foot c
  obtain ⟨s, hs, had, hbd⟩ := foot d
  have he := dist_triangle c (g r) d
  have hf := dist_triangle (g r) (g s) d
  rw [dist_comm c (g r)] at he
  rw [hg r hr s hs] at hf
  rcases le_total r s with hl | hl
  · rw [abs_of_nonpos (sub_nonpos.mpr hl)] at hf
    linarith only [he, hf, had, hbc, (max_lt_iff.mp h).2]
  rw [abs_of_nonneg (sub_nonneg.mpr hl)] at hf
  linarith only [he, hf, hac, hbd, (max_lt_iff.mp h).1]

end ZilberPink.Spectrum.Curvature

/-!
## Rays at a nearest point

The CAT(0) inequality gives a Pythagorean lower bound at
a nearest point on a segment. Shortening either segment
preserves the nearest point, so the bound passes to the rays.
-/

namespace ZilberPink.Spectrum.Curvature
open Set Filter
variable {X : Type} [MetricSpace X]

theorem projection_sq (hc : CAT0 X) {o x y : X}
    (hp : ∀ t ∈ Icc (0:ℝ) 1, ∀ v, Splits t o x v → dist o y ≤ dist v y) :
    dist o x^2 + dist o y^2 ≤ dist x y^2 := by
  by_contra! h
  have hn : 0 < dist o x^2 + 1 := by positivity
  obtain ⟨t, ht, hu⟩ := exists_between (lt_min zero_lt_one (div_pos (sub_pos.mpr h) hn))
  rw [lt_min_iff, lt_div_iff₀ hn] at hu
  obtain ⟨v, hv⟩ := hc.1.along o x t ht.le hu.1.le
  have hl := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (hp t ⟨ht.le, hu.1.le⟩ v hv)
  have hr := hc.2 o x y v t ⟨ht.le, hu.1.le⟩ hv
  rw [dist_comm y v, dist_comm y o, dist_comm y x] at hr
  linarith only [hl, hr, mul_lt_mul_of_pos_left hu.2 ht, sq_nonneg t]

theorem projection_rays (hc : CAT0 X) (hb : Busemann X) (o x y : X)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, ∀ v, Splits t o x v → dist o y ≤ dist v y)
    [PseudoMetricSpace (Blow o)]
    (hlim : ∀ v w : Blow o, Tendsto (fun n : ℕ => ((n:ℝ)+1) * dist (v.val n) (w.val n))
      (Ultrafilter.of (atTop : Filter ℕ)) (nhds (dist v w))) :
    ∃ (a b : ℝ → Blow o) (c : ℝ), Ray a (dist o x) ∧ Ray b (dist o y) ∧
      (∀ t : ℝ, 0 ≤ t → dist (a t) (b t) = t*c) ∧ 0 ≤ c ∧
      dist o x^2 + dist o y^2 ≤ c^2 ∧ c ≤ dist x y := by
  obtain ⟨a, hr, he, hu, hl⟩ := tangent_rays_lower o hb hc.1.along hlim
  refine ⟨a x, a y, _, hr x, hr y, he x y, dist_nonneg, ?_, hu x y⟩
  let D := dist o x^2 + dist o y^2
  have hd : 0 ≤ D := by unfold D; positivity
  change D ≤ _
  rw [← Real.sq_sqrt hd]
  refine (sq_le_sq₀ (Real.sqrt_nonneg D) dist_nonneg).mpr (hl x y _ ?_)
  intro s hs v w hv hw
  have hp' : ∀ t ∈ Icc (0:ℝ) 1, ∀ z, Splits t o v z → dist o w ≤ dist z w := by
    intro t ht z hz
    have hts : t*s ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg ht.1 hs.1, mul_le_one₀ ht.2 hs.1 hs.2⟩
    have hz' : Splits (t*s) o x z := by
      have hh := hz.2
      rw [hv.1] at hh
      have ho : dist o z = (t*s)*dist o x := by rw [hz.1, hv.1, mul_assoc]
      refine ⟨ho, ?_⟩
      linarith only [dist_triangle o z x, dist_triangle z v x, ho, hh, hv.2]
    linarith only [hp _ hts z hz', dist_triangle z w y, hw.1, hw.2]
  have h := projection_sq hc hp'
  rw [hv.1, hw.1, mul_pow, mul_pow, ←mul_add] at h
  apply (sq_le_sq₀ (mul_nonneg hs.1 (Real.sqrt_nonneg D)) dist_nonneg).mp
  rw [mul_pow, Real.sq_sqrt hd]
  exact h

end ZilberPink.Spectrum.Curvature

/-!
## A square between two rays

Strict triangle inequalities for the speeds and the linear separation
make the sector nondegenerate. Polarization on one line and completion
of a square give two orthogonal unit directions in the coordinate plane.
-/

namespace ZilberPink.Spectrum.Curvature
noncomputable section
open private opposite from ZilberPink.Spectrum.Curvature.Norms

section
variable (N : Point → ℝ) (hc : Continuous N) (hn : ∀ v, 0 ≤ N v)
  (hh : ∀ (t : ℝ) v, N (t • v) = |t| * N v)
  (hp : ∀ v w, N (v+w)^2 + N (v-w)^2 = 2*(N v^2 + N w^2))
include hc hh hp

/-- The squared norm on any affine line is a quadratic polynomial. -/
theorem quadratic_line (v w : Point) (t : ℝ) :
    N (t • v - w)^2 = t^2*N v^2 + N w^2 + t*(N (v-w)^2 - N v^2 - N w^2) := by
  let f (r : ℝ) := N (r • v - w)^2 - r^2*N v^2 - N w^2
  have hf : f 0 = 0 := by simp [f, opposite N hh]
  have pair (r s : ℝ) : f r + f s = 2 * f ((r+s)/2) := by
    have h := hp (((r+s)/2) • v - w) (((r-s)/2) • v)
    rw [show ((r+s)/2) • v - w + ((r-s)/2) • v = r • v - w by module,
        show ((r+s)/2) • v - w - ((r-s)/2) • v = s • v - w by module,
        hh, mul_pow, sq_abs] at h
    unfold f
    linarith only [h]
  let g : ℝ →+ ℝ :=
    { toFun := f
      map_zero' := hf
      map_add' := fun r s => by rw [pair, ← add_zero (f (r+s)), ← hf, pair, add_zero] }
  have he := map_real_smul g (show Continuous f by unfold f; fun_prop) t 1
  change f (t*1) = t * f 1 at he
  simp only [mul_one, f, one_smul, one_pow, one_mul] at he
  linarith only [he]

include hn in
private theorem frame (v w : Point) {A B c : ℝ}
    (hv : N v = A) (hw : N w = B) (hc' : N (v-w) = c) (hl : |A-B| < c) (hu : c < A+B) :
    ∃ x y : Point, N x = 1 ∧ N y = 1 ∧ N (x+y)^2 = 2 ∧ N (x-y)^2 = 2 := by
  have hA : 0 < A := by linarith only [neg_le_abs (A-B), hl, hu]
  let C := c^2-A^2-B^2
  have hdet : 0 < 4*A^2*B^2-C^2 := by
    have hcpos := (abs_nonneg _).trans_lt hl
    have h₁ := (sq_lt_sq₀ (abs_nonneg _) hcpos.le).mpr hl
    have h₂ := (sq_lt_sq₀ hcpos.le (hcpos.trans hu).le).mpr hu
    rw [sq_abs] at h₁
    unfold C
    linarith only [mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)]
  have H (t : ℝ) : N (t • v - w)^2 = t^2*A^2 + B^2 + t*C := by
    rw [quadratic_line N hc hh hp, hv, hw, hc']
  let r := -C/(2*A^2)
  let k := r • v - w
  have hr : r*(2*A^2) = -C := div_mul_cancel₀ _ (by positivity)
  have he : 4*A^2*N k^2 = 4*A^2*B^2-C^2 := by
    unfold k
    rw [H]
    linear_combination (r * (2*A^2) + C) * hr
  have hk : 0 < N k := (hn k).lt_of_ne (by rintro h; rw [← h] at he; linarith only [hdet, he])
  let x := A⁻¹ • v
  let y := (N k)⁻¹ • k
  have hx : N x = 1 := by unfold x; rw [hh, hv, abs_of_pos (inv_pos.mpr hA), inv_mul_cancel₀ hA.ne']
  have hy : N y = 1 := by unfold y; rw [hh, abs_of_pos (inv_pos.mpr hk), inv_mul_cancel₀ hk.ne']
  have shift (t : ℝ) : N ((r+t) • v - w)^2 = N k^2 + (t*A)^2 := by
    unfold k
    rw [H, H]
    linear_combination t * hr
  have hv' : N k • (x+y) = (r+N k/A) • v - w := by
    unfold x y
    rw [smul_add, smul_inv_smul₀ hk.ne', smul_smul, div_eq_mul_inv, add_smul]
    unfold k
    abel
  have had : N (x+y)^2 = 2 := by
    have h := shift (N k/A)
    rw [← hv', hh, abs_of_pos hk, mul_pow, div_mul_cancel₀ _ hA.ne'] at h
    apply mul_left_cancel₀ (pow_ne_zero 2 hk.ne')
    linarith only [h]
  refine ⟨x, y, hx, hy, had, ?_⟩
  have h := hp x y
  rw [hx, hy, had] at h
  linarith only [h]

end

open private zero_change from ZilberPink.Spectrum.Curvature.Sectors
open private finite_chords from ZilberPink.Spectrum.Curvature.Sectors

theorem sector_square {X : Type*} [PseudoMetricSpace X] (hc : Busemann X) (hi : Along X)
    (hx : Crosses (dist : X → X → ℝ)) (a b : ℝ → X) (A B c : ℝ)
    (ha : Ray a A) (hb : Ray b B) (hs : ∀ t : ℝ, 0 ≤ t → dist (a t) (b t) = t*c)
    (hl : |A-B| < c) (hu : c < A+B) :
    ∃ p q r s : X, dist p q ^2 = 1 ∧ dist q r ^2 = 1 ∧ dist r s ^2 = 1 ∧
      dist s p ^2 = 1 ∧ dist p r ^2 = 2 ∧ dist q s ^2 = 2 := by
  obtain ⟨H, h, h₁, h₂⟩ := affine_sector hc hi ha hb hs
  obtain ⟨N, hc', hn, hh, ht, hx', hd⟩ := sector_norm h hc hx
  let v : Point := (1, 0)
  let w : Point := (0, 1)
  have hv : Q v := ⟨zero_le_one, le_rfl⟩
  have hw : Q w := ⟨le_rfl, zero_le_one⟩
  have speed (u : Point) (hu : Q u) (f : ℝ → X) (D : ℝ) (hf : Ray f D)
      (h₀ : dist (H 0) (f 0) = 0) (hu' : dist (H u) (f 1) = 0) : N u = D := by
    rw [← sub_zero u, hd _ _ hu ⟨le_rfl, le_rfl⟩, zero_change hu' h₀, hf 1 0 zero_le_one le_rfl]
    simp
  have hA := speed v hv a A ha (h₁ 0 le_rfl) (h₁ 1 zero_le_one)
  have hB := speed w hw b B hb (h₂ 0 le_rfl) (h₂ 1 zero_le_one)
  have hC : N (v-w) = c := by
    rw [hd v w hv hw]
    exact (zero_change (h₁ 1 zero_le_one) (h₂ 1 zero_le_one)).trans (by simpa using hs 1 zero_le_one)
  obtain ⟨x, y, ex, ey, es, ed⟩ :=
    frame N hc' hn hh (parallelogram N hc' hn hh ht hx') v w hA hB hC hl hu
  obtain ⟨f, hf⟩ := finite_chords hd {0, x, x+y, y}
  refine ⟨f 0, f x, f (x+y), f y, ?_⟩
  simp (disch := simp) only [← hf, zero_sub, show x-(x+y) = -y by abel, add_sub_cancel_right,
    sub_zero, opposite N hh, ex, ey, es, ed, one_pow, and_self]

end
end ZilberPink.Spectrum.Curvature
