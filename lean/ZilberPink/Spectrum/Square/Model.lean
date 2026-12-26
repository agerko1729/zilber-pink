import ZilberPink.Spectrum.Hadamard

/-!
# Metric spaces for the two spectral orders

A spectral point at any positive scale is realized on a complete
geodesic CAT(0) space with prices on all finite configurations.
The realization recovers every placement at that scale, including
those whose distinct sites have zero wire distance.
-/

namespace ZilberPink.Spectrum.Square
open Tensor Curvature
noncomputable section
variable (K : Type*) [Field K] [NumberField K] (mode : OrderKind)

structure Model where
  X : Type
  [metric : MetricSpace X]
  [complete : CompleteSpace X]
  W : Config X → ℝ
  family : SpectralFamily K mode W
  nonneg : ∀ C, 0 ≤ W C
  pair_eq : ∀ a b, W (Config.pair a b) = dist a b
  geo : Geodesic X

attribute [instance] Model.metric Model.complete

namespace Model
variable {K mode} (P : Model K mode) {ι τ : Type}
    [Fintype ι] [DecidableEq ι] [Nontrivial ι] [Fintype τ] [DecidableEq τ] [Nontrivial τ]

theorem along : Along P.X := P.geo.along

theorem busemann : Busemann P.X := P.family.busemann P.nonneg P.pair_eq

theorem cat0 : CAT0 P.X := P.family.cat0 P.nonneg P.pair_eq P.geo

def value (x : Tensor ι K) (p : ι → P.X) : ℝ := P.family.prices (Config.of p) x

theorem placed (x : Tensor ι K) (g : ι → τ) (p : τ → P.X) :
    P.value x (p ∘ g) = P.value (place g x) p :=
  P.family.compatible (Config.of (p ∘ g)) (Config.of p) g rfl x

theorem value_nonneg (x : Tensor ι K) (p : ι → P.X) : 0 ≤ P.value x p := by
  let C := Config.of p
  by_cases hx : x = 0
  · simp [value,SpectralFamily.prices,hx]
  exact mul_nonneg (P.nonneg C) (Real.log_nonneg (by simpa using P.family.mono C _ _ (mode.bounded.one hx)))

theorem value_const (x : Tensor ι K) (u : P.X) : P.value x (fun _ => u) = 0 := by
  unfold value SpectralFamily.prices
  rw [P.family.compatible _ (Config.pair u u) (fun _ => false) rfl, P.pair_eq, dist_self, zero_mul]

open private rescale from ZilberPink.Spectrum.Hadamard in
theorem realizes (f : Tensor τ K →+* ℝ) (hf : MonotoneMap mode.rel f) {r : ℝ} (hr : 0 < r) :
    ∃ (P : Model K mode) (i : τ → P.X), P.W (Config.of i) = r ∧
      P.family.eval (Config.of i) = f ∧ ∀ x y, dist (i x) (i y) = r * wireDist f x y := by
  obtain ⟨Y,m,c,W,G,i,hW,hd,hu,hf',hpair,hgeo⟩ := complete_extension f hf
  let V := fun C => r * W C
  have hv C : 0 ≤ V C := mul_nonneg hr.le (hW C).1
  have hg : @Geodesic Y (rescale Y hr) := by
    intro x y
    obtain ⟨g,h₀,h₁,hm⟩ := hgeo x y
    refine ⟨g,h₀,h₁,fun s hs t ht => ?_⟩
    change r * dist (g s) (g t) = |s-t| * (r*dist x y)
    rw [hm s hs t ht,mul_left_comm]
  let P : Model K mode := @Model.mk K _ _ mode Y (rescale Y hr) c V (G.scale r) hv
    (fun a b => congrArg (r * ·) (hd a b)) hg
  exact ⟨P,i,(congrArg (r * ·) hu).trans (mul_one r),hf',fun x y => congrArg (r * ·) (hpair x y)⟩

variable (K ι)

/-- A single transport constant works in every spectral space. -/
theorem exists_lip (x : Tensor ι K) :
    ∃ b : ℝ, 0 < b ∧ ∀ (m : OrderKind) (P : Model K m) (p q : ι → P.X) (d : ℝ),
      0 ≤ d → (∀ i, dist (p i) (q i) ≤ d) → |P.value x p - P.value x q| ≤ b*d := by
  refine Quotient.inductionOn x fun A => ?_
  let a i := |Real.log (Fintype.card (A.site i))|
  have ha : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨(∑ i, a i)+1,by linarith,fun m P p q d hd h => ?_⟩
  calc
    _ ≤ ∑ i, dist (p i) (q i) * Real.log (Fintype.card (A.site i)) := by
      simpa only [P.pair_eq] using P.family.transport P.nonneg A p q
    _ ≤ ∑ i, d * a i := by
      apply Finset.sum_le_sum
      intro i _
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) dist_nonneg).trans
        (mul_le_mul_of_nonneg_right (h i) (abs_nonneg _))
    _ ≤ _ := by rw [← Finset.mul_sum]; linarith

variable {K ι}

theorem radial (x : Tensor ι K) (p q : ι → P.X) (u : P.X)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (h : ∀ i, Splits t u (q i) (p i)) :
    P.value x p ≤ t * P.value x q := by
  have hc := P.family.joint_convex P.nonneg t ht hu x (fun _ => u) q p
    (fun i => by simpa only [P.pair_eq] using (h i).1)
    (fun i => by simpa only [P.pair_eq] using (h i).2)
  change P.value x p ≤ (1-t)*P.value x (fun _ => u) + t * P.value x q at hc
  simpa only [value_const,mul_zero,zero_add] using hc

theorem dist_eq (y : ι → P.X) (i j : ι) :
    dist (y i) (y j) = P.value (wire i j) y / Real.log 2 := by
  have h := P.family.pair_width (Config.of y) i j
  rw [P.pair_eq,wireDist, ← mul_div_assoc] at h
  exact h

/-- The stated scale is exactly the width of the realizing list. -/
theorem realize (r : ℝ) (hr : 0 < r) (f : Tensor τ K →+* ℝ) (hf : MonotoneMap mode.rel f) :
    ∃ (P : Model K mode) (i : τ → P.X), ∀ x, P.value x i = r * Real.log (f x) := by
  obtain ⟨P,i,hW,hf',_⟩ := realizes f hf hr
  exact ⟨P,i,fun _ => by rw [value,SpectralFamily.prices,hW,hf']⟩

end Model
end
end ZilberPink.Spectrum.Square
