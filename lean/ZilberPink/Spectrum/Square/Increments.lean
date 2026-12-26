import Mathlib.Algebra.BigOperators.Intervals
import ZilberPink.Spectrum.Square.Smoothing

/-!
# Microscopic increments along discrete paths

For the local estimates of §A4 in OpenAI's *Adelic comparison for
tensors and Hodge filtrations*, the following discrete argument
tests decreases of distance to a forward endpoint. Reindexing by
the start of a path of length `M` gives an exact telescoping sum.
A common interpolation parameter works for a finite list of
directions and offsets. The additive group of sites can be the
integer lattice, and directions may repeat or vanish.
-/

namespace ZilberPink.Spectrum.Micro
open Curvature
noncomputable section
variable {D X ι : Type*} [AddCommGroup D] [Fintype ι]
section
variable [PseudoMetricSpace X]

/-- The scaled decrease in distance to the endpoint after the first step. -/
def decrease (J : ℝ) (g : D → X) (x w : D) (k : ℕ) : ℝ :=
  J * dist (g x) (g (x + k • w)) - J * dist (g (x + w)) (g (x + k • w))

theorem decrease_le {J : ℝ} (hJ : 0 ≤ J) (g : D → X) (x w : D) (k : ℕ) :
    decrease J g x w k ≤ J * dist (g x) (g (x + w)) := by
  unfold decrease
  linarith only [mul_le_mul_of_nonneg_left (dist_triangle (g x) (g (x+w)) (g (x + k • w))) hJ]

/-- All summands use the same endpoint. -/
theorem sum_decrease (J : ℝ) (g : D → X) (w : D) (M : ℕ) (y : D) :
    ∑ k ∈ Finset.Ioc 0 M, decrease J g (y + (M-k) • w) w k =
      J * dist (g y) (g (y + M • w)) := by
  induction M generalizing y with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le M)]
    have he : ∑ k ∈ Finset.Ioc 0 M, decrease J g (y + (M+1-k) • w) w k =
        J * dist (g (y+w)) (g (y+w + M • w)) := by
      rw [← ih (y+w)]
      refine Finset.sum_congr rfl fun k hk => ?_
      have h := (Finset.mem_Ioc.mp hk).2
      rw [show M+1-k = 1+(M-k) by omega, add_nsmul, one_nsmul, add_assoc]
    rw [he, Nat.sub_self, zero_nsmul, add_zero, decrease, add_nsmul, one_nsmul,
      add_assoc y w, add_comm w (M • w)]
    ring

/-- Single-step bounds on the full path and a lower bound on its displacement. -/
def Path (J : ℝ) (g : D → X) (y w : D) (M : ℕ) (L ε : ℝ) : Prop :=
  (∀ j : ℕ, j < M → J * dist (g (y + j • w)) (g (y + j • w + w)) ≤ L) ∧
    M * (L-ε) ≤ J * dist (g y) (g (y + M • w))

variable {J : ℝ} {g : D → X} {w y : D} {M : ℕ} {L ε : ℝ}

theorem Path.first (h : Path J g y w M L ε) (hM : 0 < M) :
    J * dist (g y) (g (y+w)) ≤ L := by simpa using h.1 0 hM

theorem Path.part (h : Path J g y w M L ε) (hJ : 0 ≤ J) (a n : ℕ) (hn : a+n ≤ M) :
    J * dist (g (y + a • w)) (g (y + (a+n) • w)) ≤ n * L := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, add_nsmul, one_nsmul, ← add_assoc, Nat.cast_add_one]
    have ht := dist_triangle (g (y + a • w)) (g (y + (a+n) • w)) (g (y + (a+n) • w + w))
    linarith only [mul_le_mul_of_nonneg_left ht hJ, ih (by omega), h.1 (a+n) (by omega)]

/-- Every endpoint in the second half of a path has almost the
prescribed average speed, by bounding the remaining tail. -/
theorem Path.speed (h : Path J g y w M L ε) (hJ : 0 ≤ J) (he : 0 ≤ ε)
    {k : ℕ} (hk : M/2 < k) (hk' : k ≤ M) :
    L - 2*ε ≤ J * dist (g y) (g (y + k • w)) / k ∧
      J * dist (g y) (g (y + k • w)) / k ≤ L := by
  have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  have hm : (M:ℝ) ≤ 2*k := by exact_mod_cast (show M ≤ 2*k by omega)
  have ht := dist_triangle (g y) (g (y + k • w)) (g (y + M • w))
  have hu := h.part hJ k (M-k) (by omega)
  rw [Nat.add_sub_of_le hk', Nat.cast_sub hk'] at hu
  refine ⟨(le_div_iff₀ hp).mpr ?_, (div_le_iff₀ hp).mpr ?_⟩
  · linarith only [h.2, hu, mul_le_mul_of_nonneg_left ht hJ, mul_le_mul_of_nonneg_right hm he]
  · simpa [mul_comm] using h.part hJ 0 k (by omega)

/-- The deficits on an entire path sum to at most `M * ε`. -/
theorem Path.sum_deficit (h : Path J g y w M L ε) :
    ∑ k ∈ Finset.Ioc 0 M, (L - decrease J g (y + (M-k) • w) w k) ≤ M * ε := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero,
    sum_decrease]
  linarith only [h.2]

variable {S U : Finset D} {b v : ι → D} {l : ι → ℝ}

/-- The path starting sites cover all backward translates used in the sum. -/
def Covers (S U : Finset D) (b v : ι → D) (M : ℕ) : Prop :=
  ∀ x ∈ S, ∀ i k, 0 < k → k ≤ M → x + b i - (M-k) • v i ∈ U

omit [Fintype ι] in
theorem Covers.start (hc : Covers S U b v M) (hM : 0 < M) {x : D} (hx : x ∈ S) (i : ι) :
    x + b i ∈ U := by simpa using hc x hx i M hM le_rfl

/-- Total deficit of all directions, origins and positive step counts. -/
theorem sum_deficit (hJ : 0 ≤ J) (hc : Covers S U b v M)
    (h : ∀ y ∈ U, ∀ i, Path J g y (v i) M (l i) ε) :
    ∑ x ∈ S, ∑ k ∈ Finset.Ioc 0 M, ∑ i, (l i - decrease J g (x+b i) (v i) k) ≤
      (U.card:ℝ) * Fintype.card ι * M * ε := by
  classical
  let f (x : D) (k : ℕ) (i : ι) := l i - decrease J g (x+b i) (v i) k
  let t (y : D) (k : ℕ) (i : ι) := l i - decrease J g (y+(M-k) • v i) (v i) k
  have step (k : ℕ) (hk : k ∈ Finset.Ioc 0 M) (i : ι) : ∑ x ∈ S, f x k i ≤ ∑ y ∈ U, t y k i := by
    let a (x : D) := x + b i - (M-k) • v i
    have ha : Function.Injective a := fun _ _ he => add_right_cancel (sub_left_inj.mp he)
    have hs : S.image a ⊆ U := by
      rintro _ hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact hc x hx i k (Finset.mem_Ioc.mp hk).1 (Finset.mem_Ioc.mp hk).2
    calc
      _ = ∑ y ∈ S.image a, t y k i := by rw [Finset.sum_image ha.injOn]; simp [f,t,a]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs fun y hy _ =>
        sub_nonneg.mpr ((decrease_le hJ g _ _ k).trans ((h y hy i).1 (M-k) (by
          obtain ⟨_,_⟩ := Finset.mem_Ioc.mp hk
          omega)))
  have reorder (s : Finset D) (r : D → ℕ → ι → ℝ) :
      ∑ x ∈ s, ∑ k ∈ Finset.Ioc 0 M, ∑ i, r x k i =
        ∑ k ∈ Finset.Ioc 0 M, ∑ i, ∑ x ∈ s, r x k i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
  change ∑ x ∈ S, ∑ k ∈ Finset.Ioc 0 M, ∑ i, f x k i ≤ _
  calc
    _ ≤ ∑ y ∈ U, ∑ k ∈ Finset.Ioc 0 M, ∑ i, t y k i := by
      rw [reorder, reorder]
      exact Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun i _ => step k hk i
    _ ≤ ∑ _y ∈ U, ∑ _i : ι, (M:ℝ)*ε := by
      refine Finset.sum_le_sum fun y hy => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun i _ => (h y hy i).sum_deficit
    _ = _ := by simp [mul_assoc]

/-- Except for the indicated number of origins, one common count
in the second half of the path works for all tests. The number
bound avoids dividing by the cardinality of an empty set. -/
theorem good_origins (hJ : 0 ≤ J) (hM : 0 < M) {δ : ℝ} (hδ : 0 < δ)
    (hc : Covers S U b v M) (h : ∀ y ∈ U, ∀ i, Path J g y (v i) M (l i) ε) :
    ∃ A : Finset D, A ⊆ S ∧
      ((S.card:ℝ) - A.card) * δ ≤ 2 * U.card * Fintype.card ι * ε ∧
      ∀ x ∈ A, ∃ k : ℕ, M/2 < k ∧ k ≤ M ∧ ∀ i,
        l i - δ ≤ decrease J g (x+b i) (v i) k ∧
        J * dist (g (x+b i)) (g (x+b i+v i)) ≤ l i := by
  classical
  let f (x : D) (k : ℕ) (i : ι) := l i - decrease J g (x+b i) (v i) k
  have hs (x : D) (hx : x ∈ S) (i : ι) := (h (x+b i) (hc.start hM hx i) i).first hM
  have hf (x : D) (hx : x ∈ S) (k : ℕ) (i : ι) : 0 ≤ f x k i :=
    sub_nonneg.mpr ((decrease_le hJ g _ _ _).trans (hs x hx i))
  let A := S.filter fun x => ∃ k : ℕ, M/2 < k ∧ k ≤ M ∧ ∀ i, f x k i ≤ δ
  have hA : A ⊆ S := Finset.filter_subset _ _
  have hbad (x : D) (hx : x ∈ S \ A) :
      (M:ℝ) * δ ≤ 2 * ∑ k ∈ Finset.Ioc 0 M, ∑ i, f x k i := by
    obtain ⟨hu, hv⟩ := Finset.mem_sdiff.mp hx
    have hk (k : ℕ) (hk : k ∈ Finset.Ioc (M/2) M) : δ ≤ ∑ i, f x k i := by
      have ha : ¬ ∀ i, f x k i ≤ δ :=
        fun hki => hv (Finset.mem_filter.mpr ⟨hu,k,(Finset.mem_Ioc.mp hk).1,(Finset.mem_Ioc.mp hk).2,hki⟩)
      push Not at ha
      obtain ⟨i,hi⟩ := ha
      exact hi.le.trans (Finset.single_le_sum (fun j _ => hf x hu k j) (Finset.mem_univ i))
    have hv' : ∑ _k ∈ Finset.Ioc (M/2) M, δ ≤ ∑ k ∈ Finset.Ioc 0 M, ∑ i, f x k i :=
      (Finset.sum_le_sum hk).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Ioc_subset_Ioc (Nat.zero_le _) le_rfl)
        (fun k _ _ => Finset.sum_nonneg fun i _ => hf x hu k i))
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc] at hv'
    have hn : (M:ℝ) ≤ 2*(↑(M-M/2):ℝ) := by
      exact_mod_cast (show M ≤ 2*(M-M/2) by omega)
    linarith only [mul_le_mul_of_nonneg_right hn hδ.le, hv']
  have ha : ∑ _x ∈ S \ A, (M:ℝ)*δ ≤ 2 * ((U.card:ℝ) * Fintype.card ι * M * ε) := calc
    _ ≤ ∑ x ∈ S \ A, 2 * ∑ k ∈ Finset.Ioc 0 M, ∑ i, f x k i := Finset.sum_le_sum hbad
    _ ≤ ∑ x ∈ S, 2 * ∑ k ∈ Finset.Ioc 0 M, ∑ i, f x k i :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun x hx _ =>
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => hf x hx k i)
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (sum_deficit hJ hc h) (by norm_num)
  refine ⟨A,hA,?_,?_⟩
  · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hA, Nat.cast_sub (Finset.card_le_card hA)] at ha
    apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hM : 0 < (M:ℝ))).mp
    linarith only [ha]
  intro x hx
  obtain ⟨hu,k,hk,hk',hgood⟩ := Finset.mem_filter.mp hx
  refine ⟨k,hk,hk',fun i => ⟨?_,hs x hu i⟩⟩
  have hi := hgood i
  unfold f at hi
  linarith only [hi]

end

variable [MetricSpace X]

/-- Comparing the first step to the interpolant at a prescribed fraction.
The two terms measure the error in the interpolant's length and the
deficit in the decrease of distance to the endpoint. -/
theorem replacement_sq (hX : CAT0 X) {a b z p : X} {J t L δ : ℝ}
    (hJ : 0 ≤ J) (ht : t ∈ Set.Icc 0 1) (hp : Splits t a z p)
    (hu : J * dist a b ≤ L) (hl : L - δ ≤ J * dist a z - J * dist b z) :
    (J * dist b p)^2 ≤ (t * (J * dist a z) - L)^2 + 2 * (t * (J * dist a z)) * δ := by
  let s := J * dist a z
  let d := J * dist a z - J * dist b z
  have hd : |d| ≤ L := by
    rw [abs_le]
    have h₁ := mul_le_mul_of_nonneg_left (dist_triangle a b z) hJ
    have h₂ := mul_le_mul_of_nonneg_left (dist_triangle b a z) hJ
    rw [dist_comm b a] at h₂
    unfold d
    constructor <;> linarith only [h₁,h₂,hu]
  have hd' : d^2 ≤ L^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg d) hd 2
  have hu' := pow_le_pow_left₀ (mul_nonneg hJ dist_nonneg) hu 2
  have hc := mul_le_mul_of_nonneg_left (hX.2 a z b p t ht hp) (sq_nonneg J)
  rw [dist_comm b a] at hc
  have hs : 0 ≤ t*s := mul_nonneg ht.1 (mul_nonneg hJ dist_nonneg)
  change L - δ ≤ d at hl
  calc
    _ ≤ (1-t)*(J * dist a b)^2 - 2*(t*s)*d + t*d^2 + (t*s)^2 := by
      dsimp only [s,d]
      linarith only [hc]
    _ ≤ (t*s-L)^2 + 2*(t*s)*δ := by
      linarith only [mul_le_mul_of_nonneg_left hu' (sub_nonneg.mpr ht.2),
        mul_le_mul_of_nonneg_left hd' ht.1, mul_le_mul_of_nonneg_left hl hs]

/-- Scaled error in replacing a good step by the point at fraction
`1 / k` of a geodesic to its forward endpoint. -/
theorem Path.replacement (hX : CAT0 X) {J L ε δ : ℝ} {g : D → X} {y w : D} {M k : ℕ}
    (h : Path J g y w M L ε) (hJ : 0 ≤ J) (he : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hk : M/2 < k) (hk' : k ≤ M) (hg : L - δ ≤ decrease J g y w k)
    {p : X} (hp : Splits (k:ℝ)⁻¹ (g y) (g (y + k • w)) p) :
    J * dist (g (y+w)) p ≤ Real.sqrt (4*ε^2 + 2*L*δ) := by
  have ht : (k:ℝ)⁻¹ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ k by omega))⟩
  let u := J * dist (g y) (g (y + k • w)) / k
  have hu : L - 2*ε ≤ u ∧ u ≤ L := h.speed hJ he hk hk'
  have hv : (u-L)^2 ≤ (2*ε)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (u-L))
      (show |u-L| ≤ 2*ε from abs_le.mpr ⟨by linarith only [hu.1], by linarith only [hu.2, he]⟩) 2
  have hc := replacement_sq hX hJ ht hp (h.first (by omega)) hg
  rw [inv_mul_eq_div] at hc
  change (J * dist (g (y+w)) p)^2 ≤ (u-L)^2 + 2*u*δ at hc
  exact Real.le_sqrt_of_sq_le (by linarith only [hc, hv, mul_le_mul_of_nonneg_right hu.2 hδ])

/-- Simultaneous geodesic replacements at one common fraction.
The same good origins also satisfy the two-sided distance estimates. -/
theorem good_replacements (hX : CAT0 X) {J ε δ : ℝ} {g : D → X} {M : ℕ}
    {S U : Finset D} {b v : ι → D} {l : ι → ℝ}
    (hJ : 0 ≤ J) (hM : 0 < M) (he : 0 ≤ ε) (hδ : 0 < δ)
    (hc : Covers S U b v M) (h : ∀ y ∈ U, ∀ i, Path J g y (v i) M (l i) ε) :
    ∃ A : Finset D, A ⊆ S ∧
      ((S.card:ℝ) - A.card) * δ ≤ 2 * U.card * Fintype.card ι * ε ∧
      ∀ x ∈ A, ∃ k : ℕ, M/2 < k ∧ k ≤ M ∧ ∃ p : ι → X, ∀ i,
        l i - δ ≤ J * dist (g (x+b i)) (g (x+b i+v i)) ∧
        J * dist (g (x+b i)) (g (x+b i+v i)) ≤ l i ∧
        Splits (k:ℝ)⁻¹ (g (x+b i)) (g (x+b i + k • v i)) (p i) ∧
        J * dist (g (x+b i+v i)) (p i) ≤ Real.sqrt (4*ε^2 + 2*l i*δ) := by
  obtain ⟨A, hA, hb, hg⟩ := good_origins hJ hM hδ hc h
  refine ⟨A, hA, hb, fun x hx => ?_⟩
  obtain ⟨k, hk, hk', hu⟩ := hg x hx
  have ht : (k:ℝ)⁻¹ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ k by omega))⟩
  have along (a z : X) : ∃ p, Splits (k:ℝ)⁻¹ a z p := by
    obtain ⟨f, hf, he', hh⟩ := hX.1 a z
    refine ⟨f (k:ℝ)⁻¹, ?_, ?_⟩
    · simpa [hf, abs_of_nonneg ht.1] using hh 0 (by simp) _ ht
    · simpa [he', abs_of_nonpos (sub_nonpos.mpr ht.2)] using hh _ ht 1 (by simp)
  choose p hp using fun i => along (g (x+b i)) (g (x+b i + k • v i))
  refine ⟨k, hk, hk', p, fun i => ⟨(hu i).1.trans (decrease_le hJ g _ _ _), (hu i).2, hp i, ?_⟩⟩
  exact Path.replacement hX (h _ (hc.start hM (hA hx) i) i) hJ he hδ.le hk hk' (hu i).1 (hp i)

end
end ZilberPink.Spectrum.Micro

/-!
## Microscopic geometry in the interior of a lattice domain

This discrete estimate implements the local geometric part of §A4
of OpenAI's *Adelic comparison for tensors and Hodge filtrations*.
Long paths stay inside balls for the maximum norm. Comparison in
the Euclidean norm controls their displacement. Telescoping gives
one common geodesic interpolation parameter outside a small
exceptional set of origins.
-/

namespace ZilberPink.Spectrum.Micro
open Filter Curvature
noncomputable section
variable {ι : Type*} [Fintype ι] (b v : ι → Site)

private def extent := 1 + ∑ i, (‖b i‖ + ‖v i‖ + ‖point (v i)‖)

private theorem extent_pos : 0 < extent b v := by
  unfold extent
  positivity

private theorem extent_bounds (i : ι) :
    ‖b i‖ ≤ extent b v ∧ ‖v i‖ ≤ extent b v ∧ ‖point (v i)‖ + 1 ≤ extent b v := by
  have h : ‖b i‖ + ‖v i‖ + ‖point (v i)‖ ≤ ∑ j, (‖b j‖ + ‖v j‖ + ‖point (v j)‖) :=
    Finset.single_le_sum (f := fun j => ‖b j‖ + ‖v j‖ + ‖point (v j)‖) (fun _ _ => by positivity) (Finset.mem_univ i)
  unfold extent
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [h, norm_nonneg (b i), norm_nonneg (v i), norm_nonneg (point (v i))]

/-- Retain only those starting sites whose full paths in every
direction are contained in the given domain. -/
private theorem interior (S D : Finset Site) {M : ℕ} (hM : 0 < M)
    (hD : ∀ x ∈ S, ∀ z : Site, ‖z‖ ≤ 3 * M * extent b v → x+z ∈ D) :
    ∃ U : Finset Site, U ⊆ D ∧ Covers S U b v M ∧
      ∀ y ∈ U, ∀ i (j : ℕ), j ≤ M → y + j • v i ∈ D := by
  classical
  let R := extent b v
  have hr : R ≤ M * R := le_mul_of_one_le_left (extent_pos b v).le (Nat.one_le_cast.mpr hM)
  have hv (i : ι) (j : ℕ) (hj : j ≤ M) : ‖j • v i‖ ≤ M * R :=
    norm_nsmul_le.trans (mul_le_mul (Nat.cast_le.mpr hj) (extent_bounds b v i).2.1
      (norm_nonneg _) (Nat.cast_nonneg _))
  let U := D.filter fun y => ∀ i (j : ℕ), j ≤ M → y + j • v i ∈ D
  refine ⟨U, Finset.filter_subset _ _, ?_, fun _ hy => (Finset.mem_filter.mp hy).2⟩
  intro x hx i k _ _
  have h (t : ι) (j : ℕ) (hj : j ≤ M) : x + b i - (M-k) • v i + j • v t ∈ D := by
    rw [show x + b i - (M-k) • v i + j • v t = x + (b i - (M-k) • v i + j • v t) by abel]
    apply hD x hx
    change ‖b i - (M-k) • v i + j • v t‖ ≤ 3*M*R
    calc
      _ ≤ ‖b i‖ + ‖(M-k) • v i‖ + ‖j • v t‖ := (norm_add_le _ _).trans
        (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ _ := by
        have hb := (extent_bounds b v i).1.trans hr
        linarith only [hb,hv i (M-k) (Nat.sub_le _ _),hv t j hj]
  exact Finset.mem_filter.mpr ⟨by simpa using h i 0 (Nat.zero_le _), h⟩

/-- The path length is a positive fraction of the scale. -/
private theorem lengths {r : ℝ} (hr : 0 < r) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ᶠ N : ℕ in atTop, 0 < N ∧ ∃ M : ℕ,
      0 < M ∧ (N:ℝ) ≤ M*T ∧ 3 * M * extent b v ≤ r * N := by
  let T := max 1 (6 * extent b v / r)
  have hT : 1 ≤ T := le_max_left _ _
  have ht := zero_lt_one.trans_le hT
  have hR : 6 * extent b v ≤ T * r := (div_le_iff₀ hr).mp (le_max_right _ _)
  refine ⟨T, hT, ?_⟩
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt T
  filter_upwards [eventually_ge_atTop N₀] with N hN
  have hn : T < (N:ℝ) := hN₀.trans_le (Nat.cast_le.mpr hN)
  have hn' := ht.trans hn
  let M := ⌈(N:ℝ)/T⌉₊
  have hm : 0 < (M:ℝ) := (div_pos hn' ht).trans_le (Nat.le_ceil _)
  have h₁ : (N:ℝ) ≤ M*T := (div_le_iff₀ ht).mp (Nat.le_ceil _)
  have h₂ : (M:ℝ)*T ≤ 2*N := by
    have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hn'.le ht.le)) ht
    rw [add_mul, div_mul_cancel₀ _ ht.ne', one_mul] at h
    linarith only [h, hn]
  refine ⟨Nat.cast_pos.mp hn',M,Nat.cast_pos.mp hm,h₁,?_⟩
  linarith only [mul_le_mul_of_nonneg_right hR hm.le, mul_le_mul_of_nonneg_right h₂ hr.le]

private theorem tolerances {η T R m : ℝ} (hη : 0 < η) (ht : 1 ≤ T) (hr : 0 < R) (hm : 0 ≤ m) :
    ∃ ξ ε δ : ℝ, 0 < ξ ∧ 0 ≤ ε ∧ 0 < δ ∧ ξ ≤ 1 ∧ ξ ≤ η ∧ δ ≤ η ∧
      (1+T)*ξ ≤ ε ∧ 200*m*ε ≤ η*δ ∧ 4*ε^2 + 2*R*δ ≤ η^2 := by
  let δ := min η (η^2 / (4*R))
  have hδ : 0 < δ := lt_min hη (by positivity)
  let ε := min (η/4) (η*δ / (200*(m+1)))
  have he : 0 < ε := lt_min (by positivity) (by positivity)
  have he' : ε ≤ η/4 := min_le_left _ _
  let ξ := min 1 (ε / (1+T))
  have hξ : 0 < ξ := lt_min zero_lt_one (by positivity)
  have h₁ : ξ * (1+T) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have h₂ : ε * (200*(m+1)) ≤ η*δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have h₃ : δ * (4*R) ≤ η^2 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨ξ,ε,δ,hξ,he.le,hδ,min_le_left _ _,?_,min_le_left _ _,?_,?_,?_⟩
  · linarith only [h₁,he',hη,mul_nonneg hξ.le (zero_le_one.trans ht)]
  · rwa [mul_comm]
  · linarith only [h₂,he]
  · linarith only [h₃, pow_le_pow_left₀ he.le he' 2, sq_nonneg η]

universe u

/-- Finite-direction microscopic estimate. The common forward
length is at least `ρ * N`, with `ρ` chosen independently of the
requested accuracy and of the target space. Every origin has both
short-step sites in the domain. Outside an exceptional set of at
most `η * N^2` origins the scaled distances and simultaneous
geodesic replacements have accuracy `η`. -/
theorem geometry {r : ℝ} (hr : 0 < r) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ η : ℝ, 0 < η → ∃ ξ : ℝ, 0 < ξ ∧
      ∀ᶠ N : ℕ in atTop, ∀ (S D : Finset Site),
        (D.card:ℝ) ≤ 100*(N:ℝ)^2 →
        (∀ x ∈ S, ∀ z : Site, ‖z‖ ≤ r*N → x+z ∈ D) →
        ∀ {X : Type u} [MetricSpace X], CAT0 X → ∀ g : Site → X,
          (∀ x ∈ D, ∀ y ∈ D, |dist (g x) (g y) - dist (atScale N x) (atScale N y)| ≤ ξ) →
          (∀ x ∈ D, ∀ i, N * dist (g x) (g (x+v i)) ≤ ‖point (v i)‖ + ξ) →
          (∀ x ∈ S, ∀ i, x+b i ∈ D ∧ x+b i+v i ∈ D) ∧
          ∃ A : Finset Site, A ⊆ S ∧ (S.card:ℝ) - A.card ≤ η * (N:ℝ)^2 ∧
            ∀ x ∈ A, ∃ k : ℕ, 0 < k ∧ ρ*N ≤ k ∧ ∃ p : ι → X, ∀ i,
              x+b i + k • v i ∈ D ∧
              |N * dist (g (x+b i)) (g (x+b i+v i)) - ‖point (v i)‖| ≤ η ∧
              Splits (k:ℝ)⁻¹ (g (x+b i)) (g (x+b i + k • v i)) (p i) ∧
              N * dist (g (x+b i+v i)) (p i) ≤ η := by
  obtain ⟨T,hT,hlen⟩ := lengths b v hr
  have ht := zero_lt_one.trans_le hT
  refine ⟨(2*T)⁻¹, by positivity, fun η hη => ?_⟩
  obtain ⟨ξ,ε,δ,hξ,he,hδ,hξ₁,hξη,hδη,herr,hcnt,hsq⟩ :=
    tolerances hη hT (extent_pos b v) (Nat.cast_nonneg (Fintype.card ι))
  refine ⟨ξ, hξ, ?_⟩
  filter_upwards [hlen] with N hlen
  obtain ⟨hN,M,hM,hlo,hhi⟩ := hlen
  intro S D hsize hdom X _ hX g hdist hstep
  obtain ⟨U,hU,hc,hpaths⟩ := interior b v S D hM fun x hx z hz => hdom x hx z (hz.trans hhi)
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  let L (i : ι) := ‖point (v i)‖ + ξ
  have hl (i : ι) : L i ≤ extent b v := (add_le_add_right hξ₁ _).trans (extent_bounds b v i).2.2
  have hp (y : Site) (hy : y ∈ U) (i : ι) : Path N g y (v i) M (L i) ε := by
    refine ⟨fun j hj => hstep _ (hpaths y hy i j hj.le) i, ?_⟩
    have h := (abs_le.mp (hdist _ (hU hy) _ (hpaths y hy i M le_rfl))).1
    rw [Smoothing.dist_long] at h
    have hu : M * ‖point (v i)‖ ≤ (dist (g y) (g (y + M • v i)) + ξ) * N :=
      (div_le_iff₀ hn).mp (by linarith only [h])
    unfold L
    linarith only [hu, mul_le_mul_of_nonneg_right hlo hξ.le, mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg M)]
  obtain ⟨A,hA,hcard,hgood⟩ := good_replacements hX hn.le hM he hδ hc hp
  refine ⟨?_,A,hA,?_,?_⟩
  · intro x hx i
    have hu := hc.start hM hx i
    exact ⟨hU hu, by simpa using hpaths _ hu i 1 hM⟩
  · have hu : (U.card:ℝ) ≤ 100 * (N:ℝ)^2 := (Nat.cast_le.mpr (Finset.card_le_card hU)).trans hsize
    apply le_of_mul_le_mul_right _ hδ
    have hh := mul_le_mul_of_nonneg_right hu (mul_nonneg (Nat.cast_nonneg (Fintype.card ι)) he)
    linarith only [hcard, hh, mul_le_mul_of_nonneg_right hcnt (sq_nonneg (N:ℝ))]
  intro x hx
  obtain ⟨k,hk,hk',p,hp⟩ := hgood x hx
  refine ⟨k, by omega, ?_, p, fun i => ?_⟩
  · have hh : (M:ℝ) ≤ 2*k := by exact_mod_cast (show M ≤ 2*k by omega)
    rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith only [hlo, mul_le_mul_of_nonneg_right hh ht.le]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hp i
  refine ⟨hpaths _ (hc.start hM (hA hx) i) i k hk', ?_, h₃, h₄.trans ?_⟩
  · unfold L at h₁ h₂
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,hξ,hξη,hδη]
  rw [Real.sqrt_le_iff]
  exact ⟨hη.le, by linarith only [hsq, mul_le_mul_of_nonneg_right (hl i) hδ.le]⟩

end
end ZilberPink.Spectrum.Micro
