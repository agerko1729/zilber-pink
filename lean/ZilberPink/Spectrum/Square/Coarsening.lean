import ZilberPink.Spectrum.Square.Smoothing
import Mathlib.Data.Int.Interval

/-!
# Passing from a fine lattice to tile origins

For the lower estimate in §A4 of OpenAI's *Adelic comparison for
tensors and Hodge filtrations*, integer division commutes with
translations by enlarged tile offsets. Each coarse site accounts
for at most the square of the refinement factor in a sum over any
translated fine domain.
-/

namespace ZilberPink.Spectrum.Smoothing
open Micro Curvature
noncomputable section

def grid (N : ℕ) : Finset D := Finset.Icc 0 (N:ℤ) ×ˢ Finset.Icc 0 (N:ℤ)

theorem mem_grid {x : D} {N : ℕ} :
    x ∈ grid N ↔ (0 ≤ x.1 ∧ x.1 ≤ N) ∧ (0 ≤ x.2 ∧ x.2 ≤ N) := by
  simp only [grid, Finset.mem_product, Finset.mem_Icc]

theorem grid_card (N : ℕ) : (grid N).card = (N+1)^2 := by
  simp only [grid, Finset.card_product, Int.card_Icc, ← pow_two]
  congr 1

theorem grid_square {x : D} {N : ℕ} (hx : x ∈ grid N) : atScale N x ∈ Scaffold.square := by
  have h (a : ℤ) (ha : 0 ≤ a ∧ a ≤ N) : (N:ℝ)⁻¹ * (a:ℝ) ∈ Set.Icc 0 1 := by
    by_cases hn : N = 0
    · simp [hn]
    rw [inv_mul_eq_div]
    exact ⟨div_nonneg (Int.cast_nonneg ha.1) (Nat.cast_nonneg _),
      (div_le_one (by positivity)).mpr (by exact_mod_cast ha.2)⟩
  obtain ⟨ha, hb⟩ := mem_grid.mp hx
  simpa only [Scaffold.square, Set.mem_setOf_eq, atScale, point, Complex.smul_re, Complex.smul_im,
    smul_eq_mul] using And.intro (h _ ha) (h _ hb)

def coarse (d : ℕ) (x : D) : D := (x.1 / d, x.2 / d)

def fiber (d : ℕ) (y : D) : Finset D :=
  Finset.Ico (y.1*d) (y.1*d + d) ×ˢ Finset.Ico (y.2*d) (y.2*d + d)

theorem fiber_card (d : ℕ) (y : D) : (fiber d y).card = d^2 := by
  simp [fiber, Int.card_Ico, pow_two]

variable {d : ℕ} (hd : 0 < d)
include hd

theorem coarse_shift (x w : D) : coarse d (x + enlarge d w) = coarse d x + w := by
  have h : (d:ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  exact Prod.ext (Int.add_mul_ediv_left _ _ h) (Int.add_mul_ediv_left _ _ h)

@[simp] theorem coarse_enlarge (x : D) : coarse d (enlarge d x) = x := by
  have h : (d:ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  exact Prod.ext (Int.mul_ediv_cancel_left _ h) (Int.mul_ediv_cancel_left _ h)

theorem mem_fiber {x y : D} : x ∈ fiber d y ↔ coarse d x = y := by
  have h : (0:ℤ) < d := Nat.cast_pos.mpr hd
  have he (a b : ℤ) : (b*d ≤ a ∧ a < b*d + d) ↔ a / (d:ℤ) = b := by
    rw [← Int.le_ediv_iff_mul_le h, ← Int.ediv_le_iff_le_mul h]
    omega
  simp only [fiber, Finset.mem_product, Finset.mem_Ico, he, coarse, Prod.ext_iff]

theorem coarse_mem {J : ℕ} {x : D} (hx : x ∈ grid (d*J)) : coarse d x ∈ grid J := by
  have h (a : ℤ) (ha : 0 ≤ a ∧ a ≤ (d*J:ℕ)) : 0 ≤ a/(d:ℤ) ∧ a/(d:ℤ) ≤ J := by
    refine ⟨Int.ediv_nonneg ha.1 (Nat.cast_nonneg _), ?_⟩
    have he := Int.ediv_le_ediv (Nat.cast_pos.mpr hd : (0:ℤ) < d) ha.2
    simpa only [Nat.cast_mul, Int.mul_ediv_cancel_left _ (Nat.cast_ne_zero.mpr hd.ne')] using he
  exact mem_grid.mpr ⟨h _ (mem_grid.mp hx).1, h _ (mem_grid.mp hx).2⟩

theorem coarse_grid (J : ℕ) : (grid (d*J)).image (coarse d) = grid J := by
  apply Finset.Subset.antisymm (Finset.image_subset_iff.mpr (fun _ hx => coarse_mem hd hx))
  intro x hx
  obtain ⟨h₁, h₂⟩ := mem_grid.mp hx
  refine Finset.mem_image.mpr ⟨enlarge d x, mem_grid.mpr ?_, coarse_enlarge hd x⟩
  have h (a : ℤ) (ha : 0 ≤ a ∧ a ≤ J) : 0 ≤ (d:ℤ)*a ∧ (d:ℤ)*a ≤ (d*J:ℕ) := by
    rw [Nat.cast_mul]
    exact ⟨mul_nonneg (Nat.cast_nonneg _) ha.1, mul_le_mul_of_nonneg_left ha.2 (Nat.cast_nonneg _)⟩
  exact ⟨h _ h₁, h _ h₂⟩

theorem coarse_remainder (x : D) : ‖x - enlarge d (coarse d x)‖ ≤ (d:ℝ) := by
  have h := (mem_fiber hd (x := x)).mpr rfl
  simp only [fiber, Finset.mem_product, Finset.mem_Ico] at h
  have he (a b : ℤ) (h : b*d ≤ a ∧ a < b*d+d) : ‖a - (d:ℤ)*b‖ ≤ (d:ℝ) := by
    change |((a - (d:ℤ)*b:ℤ):ℝ)| ≤ (d:ℝ)
    rw [mul_comm (d:ℤ), abs_of_nonneg (Int.cast_nonneg (sub_nonneg.mpr h.1))]
    exact_mod_cast (show a - b*d ≤ (d:ℤ) by omega)
  exact norm_prod_le_iff.mpr ⟨he _ _ h.1, he _ _ h.2⟩

theorem fine_enlarge (J : ℕ) (x : D) : atScale (d*J) (enlarge d x) = atScale J x := by
  rw [atScale, Nat.cast_mul, mul_inv_rev, mul_smul, ← atScale, atScale_enlarge hd]
  rfl

open private norm_point from ZilberPink.Spectrum.Square.Smoothing in
theorem coarse_dist (J : ℕ) (x : D) :
    dist (atScale (d*J) x) (atScale J (coarse d x)) ≤ 2 / J := by
  let y := enlarge d (coarse d x)
  rw [← fine_enlarge hd J, dist_comm]
  change dist (atScale (d*J) y) (atScale (d*J) x) ≤ _
  rw [← add_sub_cancel y x, dist_shift, Nat.cast_mul]
  have he := (norm_point (x-y)).trans
    (mul_le_mul_of_nonneg_left (coarse_remainder hd x) (by norm_num))
  refine (div_le_div_of_nonneg_right he (by positivity)).trans_eq ?_
  rw [mul_comm (2:ℝ), mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hd.ne')]

end
end ZilberPink.Spectrum.Smoothing

/-!
## Fine and coarse sums in the lower estimate

In this discrete adaptation of §A4 of OpenAI's *Adelic comparison for tensors and Hodge
filtrations*, compare the fine-grid error to the error at the coarse
anchors. For a synchronized price, each averaging shift gives the
same multiplicity bound before taking the mean.
-/

namespace ZilberPink.Spectrum.Smoothing
open Micro Curvature
noncomputable section
variable {d : ℕ} (hd : 0 < d)
include hd

theorem coarse_sum (S T : Finset D) (u : D) (h : ∀ x ∈ S, coarse d (x+u) ∈ T)
    (F : D → ℝ) (hF : ∀ y ∈ T, 0 ≤ F y) :
    ∑ x ∈ S, F (coarse d (x+u)) ≤ (d:ℝ)^2 * ∑ y ∈ T, F y := by
  rw [← Finset.sum_fiberwise_of_maps_to' h F, Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  have hc : (S.filter (fun x => coarse d (x+u) = y)).card ≤ d^2 := by
    rw [← fiber_card d y]
    refine Finset.card_le_card_of_injOn (fun x => x+u) ?_ (fun _ _ _ _ he => add_right_cancel he)
    exact fun _ hx => (mem_fiber hd).mpr (Finset.mem_filter.mp hx).2
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hF y hy)

variable {X : Type*} [MetricSpace X]

theorem coarse_error (J : ℕ) (f : D → X) (a : ℂ → X) {δ : ℝ}
    (ha : ∀ x ∈ Scaffold.square, ∀ y ∈ Scaffold.square, dist (a x) (a y) ≤ dist x y + δ) :
    ∑ x ∈ grid (d*J), dist (f (coarse d x)) (a (atScale (d*J) x)) ≤
      (d:ℝ)^2 * (∑ y ∈ grid J, dist (f y) (a (atScale J y))) + ((d*J:ℕ)+1:ℝ)^2 * (2/J+δ) := by
  let E y := dist (f y) (a (atScale J y))
  have hc := coarse_sum hd (grid (d*J)) (grid J) 0
    (fun x hx => by simpa only [add_zero] using coarse_mem hd hx) E (fun _ _ => dist_nonneg)
  simp only [add_zero] at hc
  calc
    _ ≤ ∑ x ∈ grid (d*J), (E (coarse d x) + (2/J+δ)) := by
      refine Finset.sum_le_sum fun x hx => (dist_triangle _ (a (atScale J (coarse d x))) _).trans ?_
      have h := ha _ (grid_square (coarse_mem hd hx)) _ (grid_square hx)
      rw [dist_comm (atScale J _)] at h
      exact add_le_add_right (h.trans (add_le_add_left (coarse_dist hd J x) δ)) _
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, grid_card, Nat.cast_pow, Nat.cast_add,
        Nat.cast_one]
      exact add_le_add_left hc _

variable [CompleteSpace X] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- All tile slots use the same offset. No independence between
slots is needed, and the tile shifts need not be smoothing directions. -/
theorem coarse_price (hb : Busemann X) (hi : Along X) (w : ι → D) (k : ℕ) [NeZero k]
    {β : Type*} (u : β → D) (P : (β → X) → ℝ) (hc : Continuous P)
    (hP : ∀ x y z : β → X, (∀ i, Splits (1/2) (x i) (y i) (z i)) → P z ≤ (P x + P y)/2)
    (S T : Finset D) (f : D → X) (hf : ∀ y ∈ T, 0 ≤ P (fun i => f (y+u i)))
    (hs : ∀ x ∈ S, ∀ t : Param ι k, coarse d (x + offset w t) ∈ T) :
    ∑ x ∈ S, P (fun i => smooth hb hi w k (f ∘ coarse d) (x + enlarge d (u i))) ≤
      (d:ℝ)^2 * ∑ y ∈ T, P (fun i => f (y + u i)) := by
  let E y := P (fun i => f (y + u i))
  let B := (d:ℝ)^2 * ∑ y ∈ T, E y
  have he (x : D) (t : Param ι k) (i : β) :
      (f ∘ coarse d) (x + enlarge d (u i) + offset w t) = f (coarse d (x + offset w t) + u i) := by
    rw [Function.comp_apply, add_right_comm x, coarse_shift hd]
  calc
    _ ≤ ∑ x ∈ S, mean (fun t : Param ι k => E (coarse d (x + offset w t))) := by
      refine Finset.sum_le_sum fun x _ => ?_
      have h := smooth_le hb hi w k P hc hP (fun _ => f ∘ coarse d) (fun i => x + enlarge d (u i))
      simpa only [he] using h
    _ = mean (fun t : Param ι k => ∑ x ∈ S, E (coarse d (x + offset w t))) := by
      simp only [mean, ← Finset.sum_div, Finset.sum_comm (s := S)]
    _ ≤ mean (fun _ : Param ι k => B) := mean_mono fun t => coarse_sum hd S T _ (fun x hx => hs x hx t) E hf
    _ = B := mean_const B

end
end ZilberPink.Spectrum.Smoothing
