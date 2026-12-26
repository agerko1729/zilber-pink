import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Isometry
import ZilberPink.MidpointChoice

/-!
# Midpoints and diagonals of a separately isometric product

The reverse quadrilateral inequality follows by testing the midpoint of one
side against both opposite vertices and the opposite side midpoint.
-/

namespace ZilberPink.Spectrum.Products
open Trace.Rectangle

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

private theorem image_mid (hX : HasMidpoints X) (hY : HasMidpoints Y)
    {f : X → Y} (hf : Isometry f) (a b : X) :
    Midpoint (f a) (f b) (f (hX.half a b)) := by
  apply midpoint_of_dist hY
  simp only [hf.dist_eq]
  have ha := hX.mid a b a
  have hb := hX.mid a b b
  rw [dist_self, dist_comm b a, dist_comm (hX.half a b)] at ha
  rw [dist_self, dist_comm (hX.half a b)] at hb
  linarith only [ha, hb]

section
variable [PseudoMetricSpace Z] (hX : HasMidpoints X) (hY : HasMidpoints Y)
    (hZ : HasMidpoints Z) (p : X → Y → Z)
    (h₁ : ∀ y, Isometry (fun x => p x y)) (h₂ : ∀ x, Isometry (p x))

include hZ h₁ h₂ in
theorem product_mid (x x' : X) (y y' : Y) :
    Midpoint (p x y) (p x' y') (p (hX.half x x') (hY.half y y')) := by
  let u := p (hX.half x x') y
  let v := p (hX.half x x') y'
  have hu : Midpoint (p x y) (p x' y) u := image_mid hX hZ (h₁ y) x x'
  have hv : Midpoint (p x y') (p x' y') v := image_mid hX hZ (h₁ y') x x'
  have hm : Midpoint u v _ := image_mid hY hZ (h₂ (hX.half x x')) y y'
  have huv : dist u v = dist y y' := (h₂ _).dist_eq _ _
  have hxy (a : Y) : dist (p x a) (p x' a) = dist x x' := (h₁ a).dist_eq _ _
  apply midpoint_of_dist hZ
  rw [dist_comm (p x y) (p _ _), dist_comm (p x' y') (p _ _)]
  have ha := hm (p x y)
  have hb := hm (p x' y')
  have h₃ := hu (p x y)
  have h₄ := hv (p x y)
  have h₅ := hu (p x' y')
  have h₆ := hv (p x' y')
  simp only [dist_self, dist_comm (p x' y) (p x y), dist_comm (p x' y') (p x y),
    dist_comm (p x y') (p x y), hxy, (h₂ x).dist_eq, (h₂ x').dist_eq, huv]
    at ha hb h₃ h₄ h₅ h₆
  linarith only [ha, hb, h₃, h₄, h₅, h₆]

include hX hY hZ h₁ h₂ in
theorem product_diagonals (x x' : X) (y y' : Y) :
    dist (p x y) (p x' y') ^ 2 + dist (p x y') (p x' y) ^ 2 =
      2 * (dist x x' ^ 2 + dist y y' ^ 2) := by
  have hxy (a : Y) : dist (p x a) (p x' a) = dist x x' := (h₁ a).dist_eq _ _
  have h := diagonals (e := p x y') (u := p x' y) (product_mid hX hY hZ p h₁ h₂ x x' y y')
  rw [dist_comm (p x' y') (p x y'), dist_comm (p x' y') (p x' y),
    hxy, hxy, (h₂ x).dist_eq, (h₂ x').dist_eq] at h
  let u := p (hX.half x x') y
  let v := p (hX.half x x') y'
  have hu : Midpoint (p x y) (p x' y) u := image_mid hX hZ (h₁ y) x x'
  have hv : Midpoint (p x y') (p x' y') v := image_mid hX hZ (h₁ y') x x'
  have huv : dist u v = dist y y' := (h₂ _).dist_eq _ _
  have ha := hu (p x y')
  have hb := hu (p x' y')
  have hc := hv u
  rw [hxy, (h₂ x).dist_eq, dist_comm (p x' y) (p x y')] at ha
  rw [hxy, (h₂ x').dist_eq] at hb
  rw [dist_comm v u, huv, hxy, dist_comm (p x y') u, dist_comm (p x' y') u] at hc
  linarith only [h, ha, hb, hc]

end

theorem product_half [MetricSpace Z] (hX : HasMidpoints X) (hY : HasMidpoints Y)
    (hZ : HasMidpoints Z) (p : X → Y → Z)
    (h₁ : ∀ y, Isometry (fun x => p x y)) (h₂ : ∀ x, Isometry (p x))
    (x x' : X) (y y' : Y) :
    p (hX.half x x') (hY.half y y') = hZ.half (p x y) (p x' y') := by
  have hm := product_mid hX hY hZ p h₁ h₂ x x' y y' (hZ.half (p x y) (p x' y'))
  obtain ⟨ha,hb⟩ := hZ.half_dists (p x y) (p x' y')
  apply eq_of_dist_eq_zero
  nlinarith only [hm, congrArg (fun d : ℝ => d ^ 2) ha, congrArg (fun d : ℝ => d ^ 2) hb]

end ZilberPink.Spectrum.Products

/-!
## Mixed squared distances in a metric product

Three ways of grouping the factors can live in different spaces. Only the
distances on triples must agree. The required diagonal identities follow
from `product_diagonals` for separately isometric midpoint products.
-/

namespace ZilberPink.Spectrum.Products
open Filter
open scoped Topology

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

def Diagonals (p : X → Y → Z) : Prop :=
  ∀ x x' y y', dist (p x y) (p x' y') ^ 2 + dist (p x y') (p x' y) ^ 2 =
    2 * (dist x x' ^ 2 + dist y y' ^ 2)

noncomputable def mixed (p : X → Y → Z) (x x' : X) (y y' : Y) : ℝ :=
  dist (p x y) (p x' y') ^ 2 - dist x x' ^ 2 - dist y y' ^ 2

section
variable {XY XZ YZ A B C : Type*}
    [PseudoMetricSpace XY] [PseudoMetricSpace XZ] [PseudoMetricSpace YZ]
    [PseudoMetricSpace A] [PseudoMetricSpace B] [PseudoMetricSpace C]
    (xy : X → Y → XY) (xz : X → Z → XZ) (yz : Y → Z → YZ)
    (p : X → YZ → A) (q : Y → XZ → B) (r : Z → XY → C)
    (hp : Diagonals p) (hq : Diagonals q) (hr : Diagonals r) (hxy : Diagonals xy)
    (eqy : ∀ x x' y y' z z', dist (q y (xz x z)) (q y' (xz x' z')) =
      dist (p x (yz y z)) (p x' (yz y' z')))
    (eqz : ∀ x x' y y' z z', dist (r z (xy x y)) (r z' (xy x' y')) =
      dist (p x (yz y z)) (p x' (yz y' z')))

include hp hq hr hxy eqy eqz

theorem three_dist (x x' : X) (y y' : Y) (z z' : Z) :
    dist (p x (yz y z)) (p x' (yz y' z')) ^ 2 =
      dist (xy x y) (xy x' y') ^ 2 + dist (xz x z) (xz x' z') ^ 2 +
        dist (yz y z) (yz y' z') ^ 2 - (dist x x' ^ 2 + dist y y' ^ 2 + dist z z' ^ 2) := by
  have h₁ := hp x x' (yz y z) (yz y' z')
  have h₂ := hq y y' (xz x z) (xz x' z')
  have h₃ := hr z' z (xy x y') (xy x' y)
  rw [eqy, eqy] at h₂
  rw [eqz, eqz, dist_comm z' z] at h₃
  linarith only [h₁, h₂, h₃, hxy x x' y y']

theorem mixed_add (x x' : X) (y y' : Y) (z z' : Z) :
    mixed p x x' (yz y z) (yz y' z') = mixed xy x x' y y' + mixed xz x x' z z' := by
  unfold mixed
  linarith only [three_dist xy xz yz p q r hp hq hr hxy eqy eqz x x' y y' z z']

end

theorem mixed_bound (p : X → Y → Z)
    (h₁ : ∀ y, Isometry (fun x => p x y)) (h₂ : ∀ x, Isometry (p x))
    (x x' : X) (y y' : Y) :
    |mixed p x x' y y'| ≤ 2 * dist x x' * dist y y' := by
  have hu := dist_triangle (p x y) (p x' y) (p x' y')
  have hl := abs_dist_sub_le (p x y) (p x' y') (p x' y)
  have hx : dist (p x y) (p x' y) = dist x x' := (h₁ y).dist_eq _ _
  rw [hx, (h₂ x').dist_eq] at hu
  rw [hx, (h₂ x').dist_eq, dist_comm y' y] at hl
  have h := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [sq_abs] at h
  unfold mixed
  exact abs_le.mpr ⟨by nlinarith only [h], by nlinarith only [pow_le_pow_left₀ dist_nonneg hu 2]⟩

/-- Only the iterated factor needs a sublinear growth estimate. -/
theorem mixed_zero_of_sublinear (a : ℝ) (M d : ℕ → ℝ)
    (hM : ∀ n, 1 ≤ n → M (n+1) = M n + M 1)
    (hb : ∀ n, 1 ≤ n → |M n| ≤ 2 * a * d n)
    (hg : Tendsto (fun n => d n / (n : ℝ)) atTop (𝓝 0)) : M 1 = 0 := by
  have he (n : ℕ) (hn : 1 ≤ n) : M n = (n : ℝ) * M 1 := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih => rw [hM n hn, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have hs : |M 1| ≤ 2 * a * 0 := by
    apply ge_of_tendsto (hg.const_mul (2 * a))
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hv := hb n hn
    rw [he n hn, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_comm] at hv
    rw [← mul_div_assoc]
    exact (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr hv
  simpa using hs

end ZilberPink.Spectrum.Products
