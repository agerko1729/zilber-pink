import ZilberPink.Spectrum.Square.Average
import Mathlib.Logic.Equiv.Fin.Rotate
import ZilberPink.Spectrum.Square.Mesh

/-!
# Finite directional smoothing

For the averaging argument in §A4 of OpenAI's *Adelic comparison for
tensors and Hodge filtrations*, use one uniform shift per prescribed
direction and two independent coordinate shifts. A cyclic permutation
in one direction leaves only the distance across its two endpoints.
-/

namespace ZilberPink.Spectrum.Smoothing
open Curvature
noncomputable section

abbrev D := ℤ × ℤ
abbrev Param (ι : Type*) (k : ℕ) := (ι → Fin k) × Fin k × Fin k
variable {ι : Type*} [Fintype ι] {k : ℕ}

def offset (w : ι → D) (t : Param ι k) : D :=
  (∑ i, (t.1 i).val • w i) + ((t.2.1.val, t.2.2.val) : D)

/-- The lattice norm here is the maximum of the two absolute coordinates. -/
theorem norm_offset (w : ι → D) (t : Param ι k) :
    ‖offset w t‖ ≤ k * (1 + ∑ i, ‖w i‖) := by
  have h (a : Fin k) : ‖(a.val:ℤ)‖ ≤ (k:ℝ) := by simp
  have hb : ‖((t.2.1.val, t.2.2.val) : D)‖ ≤ (k:ℝ) := norm_prod_le_iff.mpr ⟨h _, h _⟩
  rw [mul_add, mul_one, add_comm (k:ℝ), Finset.mul_sum]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans ?_) hb)
  exact Finset.sum_le_sum fun i _ => norm_nsmul_le.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (t.1 i).isLt.le) (norm_nonneg _))

def mean {α : Type*} [Fintype α] (f : α → ℝ) := (∑ i, f i) / Fintype.card α

theorem mean_mono {α : Type*} [Fintype α] {f g : α → ℝ} (h : ∀ i, f i ≤ g i) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

theorem mean_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    mean (fun i => f i + g i) = mean f + mean g := by
  simp only [mean, Finset.sum_add_distrib, add_div]

@[simp] theorem mean_const {α : Type*} [Fintype α] [Nonempty α] (a : ℝ) :
    mean (fun _ : α => a) = a := by simp [mean]

variable [DecidableEq ι]

abbrev without (w : ι → D) (i : ι) : {j // j ≠ i} → D := fun j => w j

def split (i : ι) : Param ι k ≃ Fin k × Param {j // j ≠ i} k :=
  ((Equiv.funSplitAt i (Fin k)).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)

theorem offset_split (w : ι → D) (i : ι) (a : Fin k) (t : Param {j // j ≠ i} k) :
    offset w ((split i).symm (a,t)) = offset (without w i) t + a.val • w i := by
  let v := (Equiv.funSplitAt i (Fin k)).symm (a, t.1)
  have he (j : {j // j ≠ i}) : v j = t.1 j := by
    simp only [v, Equiv.funSplitAt_symm_apply, dif_neg j.property]
  have hi : v i = a := by simp [v]
  change (∑ j, (v j).val • w j) + _ = _
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i, hi]
  simp only [he, offset, without]
  abel

/-- After fixing the directional shifts, the two extra shifts visit
each lattice site at most once. The same estimate applies to `without w i`. -/
theorem mean_error (w : ι → D) (k : ℕ) [NeZero k] (S : Finset D)
    (E : D → ℝ) (hE : ∀ y ∈ S, 0 ≤ E y) (x : D)
    (hx : ∀ t : Param ι k, x + offset w t ∈ S) :
    mean (fun t : Param ι k => E (x + offset w t)) ≤ (∑ y ∈ S, E y) / (k:ℝ)^2 := by
  have h (p : ι → Fin k) : ∑ j : Fin k × Fin k, E (x + offset w (p,j)) ≤ ∑ y ∈ S, E y := by
    let g (j : Fin k × Fin k) := x + offset w (p,j)
    have hg : Function.Injective g := by
      intro a b he
      have hh : ((a.1.val,a.2.val):D) = ((b.1.val,b.2.val):D) := add_left_cancel (add_left_cancel he)
      exact Prod.ext (Fin.ext (Int.ofNat_inj.mp (congrArg Prod.fst hh)))
        (Fin.ext (Int.ofNat_inj.mp (congrArg Prod.snd hh)))
    change ∑ j, E (g j) ≤ _
    rw [← Finset.sum_image hg.injOn]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun y hy _ => hE y hy)
    exact Finset.image_subset_iff.mpr fun j _ => hx (p,j)
  unfold mean
  rw [Fintype.sum_prod_type]
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => h p) (Nat.cast_nonneg _)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Param, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul, pow_two]
  exact mul_div_mul_left _ _ (by positivity)

variable {X : Type*} [MetricSpace X]

private theorem boundary_sum (f : D → X) (x w : D) (k : ℕ) [NeZero k] :
    ∑ j : Fin k, dist (f (x + (finRotate k j).val • w)) (f (x + w + j.val • w)) =
      dist (f x) (f (x + k • w)) := by
  cases k with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k =>
    rw [Finset.sum_eq_single (Fin.last k)]
    · simp only [finRotate_last, Fin.val_zero, zero_smul, add_zero, Fin.val_last, succ_nsmul, add_assoc]
      rw [add_comm w]
    · intro j _ hj
      rw [coe_finRotate_of_ne_last hj, succ_nsmul, add_assoc, add_comm w, dist_self]
    simp

variable [CompleteSpace X] (hb : Busemann X) (hi : Along X) (w : ι → D) (k : ℕ) [NeZero k]

def smooth (f : D → X) (x : D) := average hb hi (fun t : Param ι k => f (x + offset w t))

theorem smooth_dist (f g : D → X) (x y : D) :
    dist (smooth hb hi w k f x) (smooth hb hi w k g y) ≤
      mean (fun t : Param ι k => dist (f (x + offset w t)) (g (y + offset w t))) :=
  average_dist hb hi _ _

theorem smooth_le {β : Type*} (P : (β → X) → ℝ) (hc : Continuous P)
    (hP : ∀ a b c : β → X, (∀ i, Splits (1/2) (a i) (b i) (c i)) → P c ≤ (P a + P b)/2)
    (f : β → D → X) (x : β → D) :
    P (fun j => smooth hb hi w k (f j) (x j)) ≤
      mean (fun t : Param ι k => P (fun j => f j (x j + offset w t))) :=
  average_le hb hi P hc hP (fun t j => f j (x j + offset w t))

/-- All parameters except the shifted one remain uniform, including
both independent coordinate shifts. -/
theorem smooth_step (f : D → X) (x : D) (i : ι) :
    dist (smooth hb hi w k f x) (smooth hb hi w k f (x+w i)) ≤
      mean (fun t : Param {j // j ≠ i} k =>
        dist (f (x + offset (without w i) t)) (f (x + offset (without w i) t + k • w i))) / k := by
  let e := split (k := k) i
  let p := (e.trans ((finRotate k).prodCongr (Equiv.refl _))).trans e.symm
  let a (t : Param ι k) := f (x + offset w t)
  let b (t : Param ι k) := f (x + w i + offset w t)
  have hs := average_dist hb hi (a ∘ p) b
  rw [average_perm] at hs
  refine hs.trans_eq ?_
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm, Fintype.card_congr e, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul, mean, div_div, mul_comm (k:ℝ)]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  have he (j : Fin k) : p (e.symm (j,t)) = e.symm (finRotate k j,t) := by simp [p]
  rw [← boundary_sum f (x + offset (without w i) t) (w i) k]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply, he, a, b, e, offset_split]
  congr 2 <;> abel

theorem smooth_anchor (f a : D → X) (S : Finset D) (x : D) {B : ℝ}
    (hx : ∀ t : Param ι k, x + offset w t ∈ S)
    (ha : ∀ t : Param ι k, dist (a (x + offset w t)) (a x) ≤ B) :
    dist (smooth hb hi w k f x) (a x) ≤ B + (∑ y ∈ S, dist (f y) (a y)) / (k:ℝ)^2 := by
  let E y := dist (f y) (a y)
  have h := smooth_dist hb hi w k f (fun _ => a x) x x
  rw [show smooth hb hi w k (fun _ => a x) x = a x from average_const hb hi _] at h
  refine h.trans ((mean_mono (g := fun t => B + E (x + offset w t)) (fun t => ?_)).trans ?_)
  · exact (dist_triangle _ (a (x + offset w t)) _).trans (by linarith only [ha t])
  rw [mean_add, mean_const]
  exact add_le_add_right (mean_error w k S E (fun _ _ => dist_nonneg) x hx) _

/-- Use the anchor distance across the long step. Errors are charged
only at the two endpoints of the cyclic permutation. -/
theorem smooth_step_anchor (f a : D → X) (S : Finset D) (x : D) (i : ι) {B : ℝ}
    (hx : ∀ t : Param ι k, x + offset w t ∈ S)
    (hy : ∀ t : Param ι k, x + w i + offset w t ∈ S)
    (ha : ∀ y ∈ S, y + k • w i ∈ S → dist (a y) (a (y + k • w i)) ≤ B) :
    dist (smooth hb hi w k f x) (smooth hb hi w k f (x+w i)) ≤
      (B + 2 * ((∑ y ∈ S, dist (f y) (a y)) / (k:ℝ)^2)) / k := by
  let E y := dist (f y) (a y)
  let z (t : Param {j // j ≠ i} k) := x + offset (without w i) t
  have h₁ t : z t ∈ S := by
    simpa only [offset_split, Fin.val_zero, zero_smul, add_zero] using hx ((split i).symm (0,t))
  have h₂ t : z t + k • w i ∈ S := by
    have hk := NeZero.pos k
    let j : Fin k := ⟨k-1, by omega⟩
    have he := hy ((split i).symm (j,t))
    rw [offset_split] at he
    have hj : k • w i = j.val • w i + w i := by
      rw [← succ_nsmul]
      congr 1
      exact (Nat.sub_add_cancel hk).symm
    rw [hj, show z t + (j.val • w i + w i) = x + w i + (offset (without w i) t + j.val • w i) by
      unfold z; abel]
    exact he
  have hm (t) : dist (f (z t)) (f (z t + k • w i)) ≤ B + (E (z t) + E (z t + k • w i)) := by
    have h := dist_triangle4 (f (z t)) (a (z t)) (a (z t + k • w i)) (f (z t + k • w i))
    rw [dist_comm (a (z t + k • w i))] at h
    linarith only [h, ha _ (h₁ t) (h₂ t)]
  refine (smooth_step hb hi w k f x i).trans (div_le_div_of_nonneg_right ((mean_mono hm).trans ?_)
    (Nat.cast_nonneg _))
  rw [mean_add, mean_const, mean_add, two_mul]
  refine add_le_add_right (add_le_add (mean_error (without w i) k S E (fun _ _ => dist_nonneg) x h₁) ?_) B
  have he (t) : z t + k • w i = x + k • w i + offset (without w i) t := add_right_comm _ _ _
  simp only [he] at h₂ ⊢
  exact mean_error (without w i) k S E (fun _ _ => dist_nonneg) (x + k • w i) h₂

end
end ZilberPink.Spectrum.Smoothing

/-!
## A common scale for directional smoothing

For the interpolation estimate in §A4 of OpenAI's *Adelic comparison
for tensors and Hodge filtrations*, choose the tolerance before the
grid size. The smoothing length grows proportionally to the grid size.
The support condition uses the maximum norm. The directional bound
retains the Euclidean length of the direction.
-/

namespace ZilberPink.Spectrum.Smoothing
open Curvature Micro Filter
noncomputable section
variable {ι : Type*} [Fintype ι]

def radius (w : ι → D) := 1 + ∑ i, ‖w i‖

private theorem radius_pos (w : ι → D) : 0 < radius w :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => norm_nonneg _)

structure Scale (w : ι → D) (ρ ξ : ℝ) (N k : ℕ) : Prop where
  npos : 0 < N
  kpos : 0 < k
  pos : 0 < ρ
  tol_pos : 0 < ξ
  small : 8 * radius w * k ≤ ρ * N
  error : ξ + 2 * (ξ * N^2 / k^2) ≤ ρ/2
  step : N * (ξ + 2 * (ξ * N^2 / k^2)) ≤ ρ * k

theorem eventually_scale (w : ι → D) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ᶠ N : ℕ in atTop, ∃ k : ℕ, Scale w ρ ξ N k := by
  let T := max 1 (16 * radius w / ρ)
  have hT : 1 ≤ T := le_max_left _ _
  have hT' : 0 < T := zero_lt_one.trans_le hT
  have hTR : 16 * radius w ≤ T * ρ := (div_le_iff₀ hρ).mp (le_max_right _ _)
  let ξ := ρ / (2*T*(1+2*T^2))
  have hξ : 0 < ξ := by positivity
  have hsum : T * (ξ + 2*(ξ*T^2)) = ρ/2 := by unfold ξ; field_simp
  refine ⟨ξ, hξ, ?_⟩
  obtain ⟨M,hM⟩ := exists_nat_gt T
  filter_upwards [eventually_ge_atTop M] with N hN
  have hTN := hM.trans_le (Nat.cast_le.mpr hN)
  have hn : 0 < (N:ℝ) := hT'.trans hTN
  let k := ⌈(N:ℝ)/T⌉₊
  have hk : 0 < (k:ℝ) := (div_pos hn hT').trans_le (Nat.le_ceil _)
  have h₁ : (N:ℝ) ≤ k*T := (div_le_iff₀ hT').mp (Nat.le_ceil _)
  have h₂ : (k:ℝ)*T ≤ 2*N := by
    have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hn.le hT'.le)) hT'
    rw [add_mul, div_mul_cancel₀ _ hT'.ne', one_mul] at h
    linarith only [h, hTN]
  have he : ξ * N^2 / k^2 ≤ ξ * T^2 := by
    rw [mul_div_assoc, ← div_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      ((div_le_iff₀ hk).mpr (by rwa [mul_comm])) _) hξ.le
  have he' : ξ + 2 * (ξ * N^2 / k^2) ≤ ξ + 2 * (ξ*T^2) := by linarith only [he]
  refine ⟨k, Nat.cast_pos.mp hn, Nat.cast_pos.mp hk, hρ, hξ, ?_, ?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hTR hk.le, mul_le_mul_of_nonneg_right h₂ hρ.le]
  · exact he'.trans ((le_mul_of_one_le_left (by positivity) hT).trans_eq hsum)
  calc
    _ ≤ k*T * (ξ+2*(ξ*T^2)) := mul_le_mul h₁ he' (by positivity) (by positivity)
    _ = k * (ρ/2) := by rw [mul_assoc, hsum]
    _ ≤ ρ * k := by linarith only [mul_nonneg hρ.le hk.le]

private theorem point_add (x y : D) : point (x+y) = point x + point y := by
  apply Complex.ext <;> simp [point]

theorem dist_shift (N : ℕ) (x y : D) :
    dist (atScale N x) (atScale N (x+y)) = ‖point y‖ / N := by
  rw [dist_atScale, point_add, dist_eq_norm, sub_add_cancel_left, norm_neg]

theorem norm_atScale (N : ℕ) (x : D) : ‖atScale N x‖ = ‖point x‖ / N := by
  rw [atScale, norm_smul, norm_inv, Real.norm_eq_abs, Nat.abs_cast, inv_mul_eq_div]

theorem dist_long (N k : ℕ) (x y : D) :
    dist (atScale N x) (atScale N (x + k • y)) = k * ‖point y‖ / N := by
  have he : k • y = enlarge k y := by apply Prod.ext <;> simp [enlarge]
  rw [dist_shift, he, point_enlarge, norm_smul, Real.norm_eq_abs, Nat.abs_cast]

private theorem norm_point (x : D) : ‖point x‖ ≤ 2 * ‖x‖ := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  change ‖x.1‖ + ‖x.2‖ ≤ 2 * ‖x‖
  rw [Prod.norm_def, two_mul]
  exact add_le_add (le_max_left _ _) (le_max_right _ _)

namespace Scale
variable {ρ ξ : ℝ} {w : ι → D} {N k : ℕ} (h : Scale w ρ ξ N k)
include h

private theorem bounds (y : D) (hy : ‖y‖ ≤ 2 * k * radius w) :
    ‖y‖ ≤ ρ*N ∧ ‖point y‖ / N ≤ ρ/2 := by
  constructor
  · linarith only [hy, h.small, norm_nonneg y]
  rw [div_le_iff₀ (Nat.cast_pos.mpr h.npos)]
  linarith only [hy, h.small, norm_point y]

theorem offset_bound (t : Param ι k) :
    ‖offset w t‖ ≤ ρ*N ∧ ‖point (offset w t)‖ / N ≤ ρ/2 := by
  have ht : ‖offset w t‖ ≤ k * radius w := norm_offset w t
  exact h.bounds _ (by linarith only [ht, norm_nonneg (offset w t)])

theorem shifted_bound (i : ι) (t : Param ι k) :
    ‖w i + offset w t‖ ≤ ρ*N ∧ ‖point (w i + offset w t)‖ / N ≤ ρ/2 := by
  have ht : ‖offset w t‖ ≤ k * radius w := norm_offset w t
  have hw : ‖w i‖ ≤ radius w :=
    (Finset.single_le_sum (fun j _ => norm_nonneg (w j)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have he := hw.trans (le_mul_of_one_le_left (radius_pos w).le (Nat.one_le_cast.mpr h.kpos))
  exact h.bounds _ (by linarith only [he, ht, norm_add_le (w i) (offset w t)])

variable [DecidableEq ι]

theorem long_bound (i : ι) (t : Param {j // j ≠ i} k) :
    ‖k • w i + offset (without w i) t‖ ≤ ρ*N ∧
      ‖point (k • w i + offset (without w i) t)‖ / N ≤ ρ/2 := by
  have hk := h.kpos
  let j : Fin k := ⟨k-1, by omega⟩
  have he : k • w i + offset (without w i) t = w i + offset w ((split i).symm (j,t)) := by
    rw [offset_split, show k • w i = j.val • w i + w i by
      rw [← succ_nsmul]; congr 1; exact (Nat.sub_add_cancel hk).symm]
    abel
  rw [he]
  exact h.shifted_bound _ _

/-- A global bound on the sum of the errors gives uniform local
estimates at every point with a full neighborhood in the domain. -/
theorem estimates [NeZero k] {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hb : Busemann X) (hi : Along X) (S : Finset D) (f a : D → X)
    (ha : ∀ x ∈ S, ∀ y ∈ S, dist (a x) (a y) ≤ dist (atScale N x) (atScale N y) + ξ)
    (herr : ∑ x ∈ S, dist (f x) (a x) ≤ ξ * (N:ℝ)^2)
    (x : D) (hx : ∀ z : D, ‖z‖ ≤ ρ*N → x+z ∈ S) :
    dist (smooth hb hi w k f x) (a x) ≤ ρ ∧
      ∀ i, N * dist (smooth hb hi w k f x) (smooth hb hi w k f (x+w i)) ≤ ‖point (w i)‖ + ρ := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr h.npos
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr h.kpos
  have hc : x ∈ S := by simpa using hx 0 (by rw [norm_zero]; exact mul_nonneg h.pos.le hn.le)
  have h₁ (t : Param ι k) : x + offset w t ∈ S := hx _ (h.offset_bound t).1
  have h₂ (i : ι) (t : Param ι k) : x + w i + offset w t ∈ S := by
    rw [add_assoc]
    exact hx _ (h.shifted_bound i t).1
  let E := ξ * (N:ℝ)^2 / (k:ℝ)^2
  have he : 0 ≤ E := div_nonneg (mul_nonneg h.tol_pos.le (sq_nonneg _)) (sq_nonneg _)
  have he' : (∑ y ∈ S, dist (f y) (a y)) / (k:ℝ)^2 ≤ E :=
    div_le_div_of_nonneg_right herr (sq_nonneg _)
  constructor
  · have ha' (t : Param ι k) : dist (a (x + offset w t)) (a x) ≤ ρ/2 + ξ := by
      rw [dist_comm]
      refine (ha x hc _ (h₁ t)).trans ?_
      rw [dist_shift]
      exact add_le_add_left (h.offset_bound t).2 ξ
    have hu := smooth_anchor hb hi w k f a S x h₁ ha'
    linarith only [hu, he, he', h.error]
  intro i
  let B := k * ‖point (w i)‖ / N
  have ha' (y : D) (hy : y ∈ S) (hz : y + k • w i ∈ S) :
      dist (a y) (a (y + k • w i)) ≤ B + ξ := by
    simpa only [dist_long] using ha y hy _ hz
  have hu := (le_div_iff₀ hk).mp (smooth_step_anchor hb hi w k f a S x i h₁ (h₂ i) ha')
  have hu' : dist (smooth hb hi w k f x) (smooth hb hi w k f (x+w i)) * k ≤ B + (ξ + 2*E) :=
    hu.trans (by linarith only [he'])
  have hB : N * B = k * ‖point (w i)‖ := mul_div_cancel₀ _ hn.ne'
  apply le_of_mul_le_mul_right _ hk
  linarith only [mul_le_mul_of_nonneg_left hu' hn.le, h.step, hB]

end Scale
end
end ZilberPink.Spectrum.Smoothing
