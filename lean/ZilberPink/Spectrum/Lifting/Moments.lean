import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith

/-!
# Second moments of products of independent centred entries

In §A6 of OpenAI, *Adelic comparison for tensors and Hodge
filtrations*, the same lift is used in many different contractions.
Only entries with distinct indices are sampled independently.
-/

namespace ZilberPink.Spectrum.Lift
open scoped ComplexConjugate
noncomputable section

structure Mass (Ω : Type*) [Fintype Ω] where
  prob : Ω → ℝ
  nonneg : ∀ x, 0 ≤ prob x
  unit : ∑ x, prob x = 1

namespace Mass
variable {Ω : Type*} [Fintype Ω] (p : Mass Ω)

include p in
theorem inhabited : Nonempty Ω := by
  by_contra! h
  letI := h
  have he := p.unit
  simp at he

def moment (z : Ω → ℂ) := ∑ ω, p.prob ω * ‖z ω‖^2

def covariance (z w : Ω → ℂ) : ℂ := ∑ ω, (p.prob ω : ℂ) * (z ω * conj (w ω))

variable {X : Type*} [Fintype X] (z : X → Ω → ℂ)

private theorem expand :
    (p.moment (fun ω => ∑ x, z x ω) : ℂ) = ∑ x, ∑ y, p.covariance (z x) (z y) := by
  simp only [moment, covariance, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
    ← Complex.mul_conj', map_sum]
  simp_rw [Finset.sum_mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- In a group of coincident choices no cancellation is assumed. -/
theorem grouped {Y : Type*} [DecidableEq Y] (label : X → Y) (g : X → ℝ) (d : ℝ)
    (hd : ∀ x, ((Finset.univ.filter fun y => label y = label x).card:ℝ) ≤ d)
    (hb : ∀ x ω, ‖z x ω‖ ≤ g x)
    (hz : ∀ x y, label x ≠ label y → p.covariance (z x) (z y) = 0) :
    p.moment (fun ω => ∑ x, z x ω) ≤ d * ∑ x, (g x)^2 := by
  let v (x y : X) := if label y = label x then (g x)^2/2 else 0
  have hxy (x y : X) : ‖p.covariance (z x) (z y)‖ ≤ v x y + v y x := by
    by_cases h : label y = label x
    · simp only [v, if_pos h, if_pos h.symm]
      unfold covariance
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ ω, p.prob ω * (g x ^ 2 / 2 + g y ^ 2 / 2) := by
          apply Finset.sum_le_sum
          intro ω _
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (p.nonneg ω),
            norm_mul, Complex.norm_conj]
          apply mul_le_mul_of_nonneg_left _ (p.nonneg ω)
          have b := mul_le_mul (hb x ω) (hb y ω) (norm_nonneg _) ((norm_nonneg _).trans (hb x ω))
          linarith only [b, sq_nonneg (g x - g y)]
        _ = _ := by rw [← Finset.sum_mul, p.unit, one_mul]
    simp only [hz x y (Ne.symm h), norm_zero, v, if_neg h, if_neg (Ne.symm h), add_zero, le_refl]
  have hs (x : X) : ∑ y, v x y ≤ d * (g x)^2/2 := by
    unfold v
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (hd x) (by positivity)
  let M := p.moment (fun ω => ∑ x, z x ω)
  calc
    M ≤ ‖(M:ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ ∑ x, ∑ y, (v x y + v y x) := by
      rw [show (M:ℂ) = _ from expand p z]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => hxy x y))
    _ ≤ _ := by
      have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hs x)
      simp_rw [div_eq_mul_inv] at h
      rw [← Finset.sum_mul, ← Finset.mul_sum] at h
      simp only [Finset.sum_add_distrib]
      rw [show ∑ x, ∑ y, v y x = ∑ x, ∑ y, v x y from Finset.sum_comm]
      linarith only [h]

/-- One draw works for all tests. No independence of the tests is needed. -/
theorem choose_sample (r : ℝ) (h : ∑ x, p.moment (z x) ≤ r^2) (hr : 0 ≤ r) :
    ∃ ω, ∀ x, ‖z x ω‖ ≤ r := by
  classical
  letI := p.inhabited
  let g ω := ∑ x, ‖z x ω‖ ^ 2
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
  have hb : g k ≤ ∑ ω, p.prob ω * g ω := calc
    _ = ∑ ω, p.prob ω * g k := by rw [← Finset.sum_mul, p.unit, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (hk ω hω) (p.nonneg ω)
  have ha : ∑ ω, p.prob ω * g ω = ∑ x, p.moment (z x) := by
    simp only [g, Finset.mul_sum, moment]
    exact Finset.sum_comm
  refine ⟨k, fun x => (sq_le_sq₀ (norm_nonneg _) hr).mp ?_⟩
  exact (Finset.single_le_sum (fun j _ => sq_nonneg ‖z j k‖) (Finset.mem_univ x)).trans
    (hb.trans (ha.le.trans h))

variable {I : Type*} [Fintype I] [DecidableEq I]
    {A : I → Type*} [∀ i, Fintype (A i)] (w : ∀ i, Mass (A i))

def independent : Mass (∀ i, A i) where
  prob ω := ∏ i, (w i).prob (ω i)
  nonneg _ := Finset.prod_nonneg fun _ _ => (w _).nonneg _
  unit := by rw [← Fintype.prod_sum (fun i => (w i).prob)]; simp only [unit, Finset.prod_const_one]

variable (f : ∀ i, A i → ℂ)

private def term (s : Finset I) (i : I) (u : A i) := if i ∈ s then f i u else 1

def column (s : Finset I) (ω : ∀ i, A i) := ∏ i ∈ s, f i (ω i)

omit [∀ i, Fintype (A i)] in
private theorem column_eq (s : Finset I) (ω : ∀ i, A i) :
    column f s ω = ∏ i, term f s i (ω i) := by
  simp [term, column]

/-- Distinct sets of centred coordinates give orthogonal products,
even if most of the coordinates are shared. -/
theorem orthogonal (hf : ∀ i, ∑ u, ((w i).prob u : ℂ) * f i u = 0)
    {s t : Finset I} (h : s ≠ t) :
    (independent w).covariance (column f s) (column f t) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ s ↔ i ∈ t) := by
    by_contra! he
    exact h (Finset.ext he)
  let B i u := ((w i).prob u : ℂ) * (term f s i u * conj (term f t i u))
  have hB : ∑ u, B i u = 0 := by
    by_cases h₁ : i ∈ s
    · have h₂ : i ∉ t := fun h₂ => hi ⟨fun _ => h₂, fun _ => h₁⟩
      simpa only [B, term, if_pos h₁, if_neg h₂, map_one, mul_one] using hf i
    have h₂ : i ∈ t := by tauto
    simpa only [B, term, if_neg h₁, if_pos h₂, one_mul, map_sum, map_mul, Complex.conj_ofReal,
      map_zero] using congrArg (starRingEnd ℂ) (hf i)
  unfold covariance
  simp only [independent, column_eq, Complex.ofReal_prod, map_prod, ← Finset.prod_mul_distrib]
  change ∑ ω : ∀ i, A i, ∏ j, B j (ω j) = 0
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_zero (Finset.mem_univ i) hB

theorem products (hf : ∀ i, ∑ u, ((w i).prob u : ℂ) * f i u = 0)
    (s : X → Finset I) (c : X → ℂ) (g : X → ℝ) (d : ℝ)
    (hd : ∀ x, ((Finset.univ.filter fun y => s y = s x).card:ℝ) ≤ d)
    (hb : ∀ x ω, ‖c x * column f (s x) ω‖ ≤ g x) :
    (independent w).moment (fun ω => ∑ x, c x * column f (s x) ω) ≤ d * ∑ x, (g x)^2 := by
  refine grouped (independent w) (fun x ω => c x * column f (s x) ω) s g d hd hb fun x y h => ?_
  have hv := orthogonal w f hf h
  calc
    _ = (c x * conj (c y)) * (independent w).covariance (column f (s x)) (column f (s y)) := by
      simp only [covariance, map_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [hv, mul_zero]

end Mass
end
end ZilberPink.Spectrum.Lift

/-!
## Lifted and unlifted entries in the same contraction

In the second moment the cost in input dimensions is confined
to the coordinates at which the entries were left unchanged.
-/

namespace ZilberPink.Spectrum.Lift
open Mass
noncomputable section
variable {I J Y : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype Y] {D : J → Type*} [∀ j, Fintype (D j)]
    (π : Y → ∀ j, D j) (loc : (Σ j, D j) ↪ I) (s : Finset J)

private def chosen (y : Y) : Finset I := s.image (fun j => loc ⟨j, π y j⟩)

omit [Fintype I] in
private theorem size (hπ : Function.Injective π) (y : Y) :
    (Finset.univ.filter (fun x => chosen π loc s x = chosen π loc s y)).card ≤
    ∏ j ∈ Finset.univ \ s, Fintype.card (D j) := by
  classical
  let F := Finset.univ.filter (fun x => chosen π loc s x = chosen π loc s y)
  let r := Finset.univ \ s
  let pick : F → (∀ j : r, D j.val) := fun x j => π x.val j.val
  have hi : Function.Injective pick := by
    intro x z hx
    apply Subtype.ext
    apply hπ
    funext j
    by_cases h : j ∈ s
    · have he := ((Finset.mem_filter.mp x.property).2).trans ((Finset.mem_filter.mp z.property).2).symm
      have hj : loc ⟨j, π x.val j⟩ ∈ chosen π loc s z.val := by
        rw [←he]
        exact Finset.mem_image_of_mem _ h
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hj
      have hl := loc.injective hk
      have heq : k = j := congrArg Sigma.fst hl
      subst k
      exact eq_of_heq (Sigma.mk.inj hl.symm).2
    exact congrFun hx ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
  have hv := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_coe, Fintype.card_pi, Finset.prod_coe_sort r (fun j => Fintype.card (D j))] at hv
  exact hv

variable {A : I → Type*} [∀ i, Fintype (A i)] (w : ∀ i, Mass (A i))
    (f : ∀ i, A i → ℂ) (g : I → ℂ)

/-- Shared indices refer to the same draw. -/
def mix (ω : ∀ i, A i) (j : J) (y : Y) : ℂ :=
  let i := loc ⟨j, π y j⟩
  if j ∈ s then f i (ω i) else g i

def contract (v : Y → ℂ) (ω : ∀ i, A i) := ∑ y, v y * ∏ j, mix π loc s f g ω j y

/-- The squared norm of the input is multiplied by the squared
bound on the product of entries and the unlifted dimensions. -/
theorem mixed_moment (hπ : Function.Injective π) (v : Y → ℂ)
    (hf : ∀ i, ∑ u, ((w i).prob u : ℂ) * f i u = 0)
    {b : ℝ} (hb : ∀ ω y, ‖∏ j, mix π loc s f g ω j y‖ ≤ b) :
    (independent w).moment (contract π loc s f g v) ≤
      ((∏ j ∈ Finset.univ \ s, Fintype.card (D j) : ℕ):ℝ) * b^2 * ∑ y, ‖v y‖^2 := by
  classical
  let d y := ∏ j ∈ Finset.univ \ s, g (loc ⟨j, π y j⟩)
  have he ω y : d y * column f (chosen π loc s y) ω = ∏ j, mix π loc s f g ω j y := by
    have hi : Function.Injective (fun j => loc ⟨j, π y j⟩) :=
      fun _ _ h => congrArg Sigma.fst (loc.injective h)
    simp only [d, chosen, column, Finset.prod_image hi.injOn, mix, Finset.prod_ite,
      Finset.filter_mem_eq_of_subset (Finset.subset_univ s), Finset.sdiff_eq_filter]
    exact mul_comm _ _
  have h := products w f hf (chosen π loc s) (fun y => v y * d y) (fun y => b * ‖v y‖)
    _ (fun y => Nat.cast_le.mpr (size π loc s hπ y))
    (fun y ω => by
      rw [mul_assoc, he, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hb ω y) (norm_nonneg _))
  simpa only [mul_assoc, he, contract, mul_pow, ←Finset.mul_sum] using h

end
end ZilberPink.Spectrum.Lift
