import ZilberPink.Spectrum.Geodesics
import Mathlib.Analysis.Convex.Jensen

/-!
# Joint endpoint laws on a geodesic space

On a product of constant-speed segments the price is convex in
the vector of parameters. The mean of the endpoint vectors is
determined by the individual marginals, even for dependent choices.
-/

namespace ZilberPink.Spectrum.ModularFamily
open SpectralFamily
open Set
variable {X K : Type*} [MetricSpace X] [Field K] [NumberField K] {W : Config X → ℝ}
  (F : ModularFamily K W) (hW : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
include hW hd

private theorem convex_prices (x : Tensor ι K) (g : ι → ℝ → X) (L : ι → ℝ)
    (hg : ∀ i, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, dist (g i s) (g i t) = |s-t| * L i) :
    ConvexOn ℝ {t : ι → ℝ | ∀ i, t i ∈ Icc 0 1}
      (fun t => F.prices (Config.of (fun i => g i (t i))) x) := by
  have hc : Convex ℝ {t : ι → ℝ | ∀ i, t i ∈ Icc 0 1} :=
    fun _ hu _ hv _ _ ha hb hs i => convex_Icc 0 1 (hu i) (hv i) ha hb hs
  refine ⟨hc, fun u hu v hv s t hs ht he => ?_⟩
  have he' : s = 1-t := by linarith
  subst s
  let z := (1-t) • u + t • v
  have hz : ∀ i, z i ∈ Icc 0 1 := hc hu hv hs ht he
  apply F.joint_convex hW t ht (sub_nonneg.mp hs)
  · intro i
    rw [hd, hd, hg i _ (hu i) _ (hz i), hg i _ (hu i) _ (hv i)]
    rw [show u i - z i = t * (u i - v i) by simp [z]; ring, abs_mul, abs_of_nonneg ht, mul_assoc]
  intro i
  rw [hd, hd, hg i _ (hz i) _ (hv i), hg i _ (hu i) _ (hv i)]
  rw [show z i - v i = (1-t) * (u i - v i) by simp [z]; ring, abs_mul, abs_of_nonneg hs, mul_assoc]

/-- Simultaneous interpolation with arbitrary fractions and any finite
joint law having the specified marginals. -/
theorem joint_law
    (hi : ∀ a b : X, ∃ g : ℝ → X, g 0 = a ∧ g 1 = b ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, dist (g s) (g t) = |s-t| * dist a b)
    (x : Tensor ι K) (a b z : ι → X) (t : ι → ℝ) (ht : ∀ i, t i ∈ Icc 0 1)
    (h₁ : ∀ i, dist (a i) (z i) = t i * dist (a i) (b i))
    (h₂ : ∀ i, dist (z i) (b i) = (1-t i) * dist (a i) (b i))
    {J : Type*} [Fintype J] (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (chooseB : J → ι → Bool) (hm : ∀ i, (∑ j, if chooseB j i then w j else 0) = t i) :
    F.prices (Config.of z) x ≤
      ∑ j, w j * F.prices (Config.of (fun i => if chooseB j i then b i else a i)) x := by
  choose g h₀ h' hg using fun i => hi (a i) (b i)
  have hz : (fun i => g i (t i)) = z := by
    funext i
    have hp := hg i 0 (by simp) (t i) (ht i)
    have hq := hg i (t i) (ht i) 1 (by simp)
    rw [h₀, zero_sub, abs_neg, abs_of_nonneg (ht i).1] at hp
    rw [h', abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (ht i).2)] at hq
    have hl := F.dist_convex hW hd _ (ht i).1 (ht i).2 hp hq (h₁ i) (h₂ i)
    simpa using hl
  let v (j : J) (i : ι) : ℝ := if chooseB j i then 1 else 0
  have hv (j : J) (i : ι) : v j i ∈ Icc 0 1 := by unfold v; split <;> simp
  have he : ∑ j, w j • v j = t := by
    funext i
    simpa [Finset.sum_apply, v, mul_ite] using hm i
  have hh (j : J) : (fun i => g i (v j i)) = fun i => if chooseB j i then b i else a i := by
    funext i
    simp only [v, apply_ite (g i), h₀, h']
  let H (y : ι → X) := F.prices (Config.of y) x
  have hc : ConvexOn ℝ {s : ι → ℝ | ∀ i, s i ∈ Icc 0 1} (fun s => H (fun i => g i (s i))) :=
    convex_prices F hW hd x g _ hg
  have hl := hc.map_sum_le (fun j _ => hw j) hs (fun j _ => hv j)
  simp only [he, hz, hh, smul_eq_mul] at hl
  exact hl

end ZilberPink.Spectrum.ModularFamily

/-!
## Joint endpoint laws for modular spectral points

A finite spectral point has a complete geodesic extension.
Jensen's inequality on a product of segments there applies to
any law with the specified marginals. The outcome depends only
on the original sites, so it descends to the spectral point.
-/

namespace ZilberPink.Spectrum
open Tensor
noncomputable section
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [Fintype τ] [DecidableEq τ] [Nontrivial τ]
    {K X J : Type*} [Field K] [NumberField K] [Fintype J]

theorem Tensor.modular_joint_law (f : Tensor τ K →+* ℝ) (hf : MonotoneMap blocked f)
    (x : Tensor ι K) (a b z : ι → τ) (t : ι → ℝ) (ht : ∀ i, t i ∈ Set.Icc 0 1)
    (hl : ∀ i, wireDist f (a i) (z i) = t i * wireDist f (a i) (b i))
    (hr : ∀ i, wireDist f (z i) (b i) = (1-t i) * wireDist f (a i) (b i))
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (choice : J → ι → Bool) (hm : ∀ i, (∑ j, if choice j i then w j else 0) = t i) :
    Real.log (f (place z x)) ≤
      ∑ j, w j * Real.log (f (place (fun i => if choice j i then b i else a i) x)) := by
  obtain ⟨Y, hy, cy, W, F, k, hW, hd, hu, he, hk, hg⟩ := complete_extension (mode := .modular) f hf
  letI := hy
  letI := cy
  have h := ModularFamily.joint_law F (fun C => (hW C).1) hd hg x (k ∘ a) (k ∘ b) (k ∘ z) t ht
    (by simpa only [Function.comp_apply, hk] using hl)
    (by simpa only [Function.comp_apply, hk] using hr) w hw hs choice hm
  have hv (p : ι → τ) : F.prices (Config.of (k ∘ p)) x = Real.log (f (place p x)) := by
    unfold SpectralFamily.prices
    rw [F.compatible (Config.of (k ∘ p)) (Config.of k) p rfl x, hu, he, one_mul]
  rw [hv] at h
  refine h.trans_eq (Finset.sum_congr rfl fun j _ => ?_)
  rw [← hv]
  have hj : (fun i => if choice j i then (k ∘ b) i else (k ∘ a) i) =
      k ∘ (fun i => if choice j i then b i else a i) := by
    funext i
    simp only [Function.comp_apply, apply_ite k]
  rw [hj]

/-- Arbitrary dependence among endpoint choices is allowed. Neither
geodesic completeness of the original space nor positivity of the
width of a particular list is required. -/
theorem ModularFamily.coupling {W : Config X → ℝ} (F : ModularFamily K W)
    (hW : ∀ C, 0 ≤ W C) (x : Tensor ι K)
    (a b z : ι → X) (t : ι → ℝ) (ht : ∀ i, t i ∈ Set.Icc 0 1)
    (hl : ∀ i, W (Config.pair (a i) (z i)) = t i * W (Config.pair (a i) (b i)))
    (hr : ∀ i, W (Config.pair (z i) (b i)) = (1-t i) * W (Config.pair (a i) (b i)))
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (choice : J → ι → Bool) (hm : ∀ i, (∑ j, if choice j i then w j else 0) = t i) :
    F.prices (Config.of z) x ≤
      ∑ j, w j * F.prices (Config.of (fun i => if choice j i then b i else a i)) x := by
  let i := Classical.arbitrary ι
  letI : Nontrivial (ι ⊕ (ι ⊕ ι)) := ⟨⟨.inl i, .inr (.inl i), by simp⟩⟩
  let C := Config.of (Sum.elim a (Sum.elim b z))
  let u : ι → C.leg := Sum.inl
  let v : ι → C.leg := fun i => .inr (.inl i)
  let y : ι → C.leg := fun i => .inr (.inr i)
  let c (j : J) (i : ι) := if choice j i then v i else u i
  have hz := F.compatible (Config.of z) C y rfl x
  have hc (j : J) := F.compatible (Config.of (fun i => if choice j i then b i else a i))
    C (c j) (by funext i; unfold c; simp only [Function.comp_apply, apply_ite C.point]; rfl) x
  unfold SpectralFamily.prices
  simp_rw [hz, hc]
  by_cases he : W C = 0
  · simp [he]
  have eq_dist (a b c d : C.leg) (s : ℝ)
      (hs : W (Config.pair (C.point a) (C.point b)) = s * W (Config.pair (C.point c) (C.point d))) :
      wireDist (F.eval C) a b = s * wireDist (F.eval C) c d := by
    rw [F.pair_width C, F.pair_width C, mul_left_comm s] at hs
    exact mul_left_cancel₀ he hs
  have hj := modular_joint_law (F.eval C) (F.mono C) x u v y t ht
    (fun i => eq_dist _ _ _ _ (t i) (hl i)) (fun i => eq_dist _ _ _ _ (1-t i) (hr i))
    w hw hs choice hm
  refine (mul_le_mul_of_nonneg_left hj (hW C)).trans_eq ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

end
end ZilberPink.Spectrum
