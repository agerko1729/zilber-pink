import ZilberPink.Spectrum.Splitting
import ZilberPink.Spectrum.Exterior
import ZilberPink.Spectrum.Transport

/-! # Evaluation after placing the legs of a tensor -/

namespace ZilberPink.Spectrum.Tensor
noncomputable section
variable {ι τ : Type} {K : Type*}

def withEnds (g : ι → τ) (a b : τ) : ι ⊕ Bool → τ :=
  Sum.elim g (fun i => if i then b else a)

variable [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] [Field K]
  (F : Tensor τ K →+* ℝ)

def value (g : ι → τ) (x : Tensor ι K) : ℝ := F (place g x)

@[simp] theorem value_zero [Nonempty ι] (g : ι → τ) : value F g 0 = 0 := by
  simp [value, place_zero]

theorem value_pow [Nonempty ι] (g : ι → τ) (x : Tensor ι K) (n : ℕ) :
    value F g (x^n) = (value F g x)^n := by
  change F (placement g (x^n)) = _
  rw [map_pow, map_pow]
  rfl

variable (hF : MonotoneMap (· ≤ ·) F)
include hF

theorem value_nonneg [Nonempty τ] (g : ι → τ) (x : Tensor ι K) : 0 ≤ value F g x := by
  simpa [value] using hF _ _ (bounded.zero (place g x))

theorem one_le_value [Nonempty ι] (g : ι → τ) {x : Tensor ι K} (hx : x ≠ 0) : 1 ≤ value F g x := by
  simpa [value, place_one] using hF _ _ (place_mono g (bounded.one hx))

theorem value_pos [Nonempty ι] (g : ι → τ) {x : Tensor ι K} (hx : x ≠ 0) : 0 < value F g x :=
  zero_lt_one.trans_le (one_le_value F hF g hx)

end
end ZilberPink.Spectrum.Tensor

/-!
## Bounds for splitting a marked tensor leg

Adjoin one shared label and recover the resulting tensor from two
arrays. At intermediate sites the two arrays use opposite routes.
The choice of exterior degree controls the relative cost of each route.
-/

namespace ZilberPink.Spectrum.Tensor
noncomputable section
variable {ι τ : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
  [Field K] (F : Tensor τ K →+* ℝ) (hF : MonotoneMap (· ≤ ·) F)
include hF

private theorem link_exp (a b : τ) {R : ℕ} (hR : 0 < R) :
    F (link a b R) = Real.exp (wireDist F a b * Real.log R) := by
  have h : 1 ≤ F (link a b R) := by
    have hl := (bounded (ι := Bool) (K := K)).nat (show 1 ≤ R from hR)
    simpa [link, place_one] using hF _ _ (place_mono (fun i : Bool => if i then b else a) hl)
  rw [← log_wire_label F hF a b R]
  exact (Real.exp_log (zero_lt_one.trans_le h)).symm

private theorem link_bound (a b : τ) {R U : ℕ} (hR : 0 < R) (m : ℝ)
    (hU : (U : ℝ) ≤ Real.exp m * R) :
    F (link a b U) ≤ Real.exp (wireDist F a b * (m + Real.log R)) := by
  rcases U.eq_zero_or_pos with rfl | hu
  · simp only [link, Nat.cast_zero, place_zero, map_zero]
    exact (Real.exp_pos _).le
  rw [link_exp F hF a b hu, Real.exp_le_exp]
  refine mul_le_mul_of_nonneg_left ?_ (wireDist_laws F hF a b a).1
  have h := Real.log_le_log (Nat.cast_pos.mpr hu) hU
  rwa [Real.log_mul (Real.exp_ne_zero _) (Nat.cast_ne_zero.mpr hR.ne'), Real.log_exp] at h

variable [Nonempty τ]

private theorem path_bound (a z b : τ) (hd : 0 < wireDist F a b) (t : ℝ)
    (ha : wireDist F a z = t * wireDist F a b) (hb : wireDist F z b = (1-t) * wireDist F a b)
    {R U V : ℕ} (hR : 0 < R) (m l : ℝ)
    (hu : (U : ℝ) ≤ Real.exp (m / wireDist F a b) * R)
    (hv : (V : ℝ) ≤ Real.exp (l / wireDist F a b) * R) :
    F (link a z U) * F (link z b V) ≤ F (link a b R) * Real.exp (t*m + (1-t)*l) := by
  have h₀ : 0 ≤ F (link z b V) := by simpa using hF _ _ (bounded.zero (link z b V))
  refine (mul_le_mul (link_bound F hF a z hR _ hu) (link_bound F hF z b hR _ hv)
    h₀ (Real.exp_pos _).le).trans_eq ?_
  rw [link_exp F hF a b hR, ← Real.exp_add, ← Real.exp_add, ha, hb]
  apply congrArg Real.exp
  field_simp
  ring

/-- One split works simultaneously for every placement. The real parameter
distributes cost between the two children when the marked leg is between
the endpoints. At either endpoint each child has a separate uniform bound. -/
theorem split_value (x : Tensor ι K) (p : ι) (a b : τ) (hd : 0 < wireDist F a b) (c : ℝ) :
    ∃ (x₁ x₂ : Tensor (ι ⊕ Bool) K) (w : ℝ), 0 < w ∧ ∀ g : ι → τ,
      value F g x * w ≤ value F (withEnds g a b) x₁ + value F (withEnds g a b) x₂ ∧
      (g p = a ∨ g p = b →
        value F (withEnds g a b) x₁ ≤ value F g x * w ∧
        value F (withEnds g a b) x₂ ≤ value F g x * w) ∧
      ∀ t : ℝ, wireDist F a (g p) = t * wireDist F a b →
        wireDist F (g p) b = (1-t) * wireDist F a b →
        value F (withEnds g a b) x₁ ≤ value F (Function.update g p b) x * w * Real.exp ((1-t)*c) ∧
        value F (withEnds g a b) x₂ ≤ value F (Function.update g p a) x * w * Real.exp (-t*c) := by
  classical
  refine Quotient.inductionOn x fun T => ?_
  obtain ⟨R, U, V, hR, hU, hV, P, D, Q, J, h⟩ :=
    exterior_identity (T.site p) K (Real.exp (c / wireDist F a b)) (Real.exp_pos _)
  let A := fun i j α β => ∑ k, P i α k * D j k β
  let B := fun i j α β => ∑ k, Q j α k * J i k β
  refine ⟨ofRaw (T.child p A), ofRaw (T.child p B), F (link a b R), ?_, fun g => ⟨?_, ?_, ?_⟩⟩
  · rw [link_exp F hF a b hR]
    exact Real.exp_pos _
  · have hh := hF _ _ (child_sum T p g a b A B h)
    rw [map_mul, map_add] at hh
    exact hh
  · intro hgp
    have ht (C : T.site p → T.site p → Fin R → Fin R → K) :=
      (hF _ _ (child_endpoint T p C g a b hgp)).trans_eq (F.map_mul _ _)
    exact ⟨ht A, ht B⟩
  intro t ha hb
  have h₀ : (R : ℝ) ≤ Real.exp (0 / wireDist F a b) * R := by simp
  have hm : (V : ℝ) ≤ Real.exp (-c / wireDist F a b) * R := by
    rwa [neg_div, Real.exp_neg]
  constructor
  · have hh := hF _ _ (child_via T p A g a b P D (fun _ _ _ _ => rfl))
    have hl := path_bound F hF a (g p) b hd t ha hb hR 0 c h₀ hU
    rw [mul_zero, zero_add] at hl
    rw [map_mul, map_mul, mul_assoc] at hh
    rw [mul_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_left hl (value_nonneg F hF _ _))
  have hh := hF _ _ (child_via' T p B g a b Q J (fun _ _ _ _ => rfl))
  have hl := path_bound F hF a (g p) b hd t ha hb hR (-c) 0 hm h₀
  rw [mul_zero, add_zero, mul_neg, ← neg_mul] at hl
  rw [map_mul, map_mul, mul_assoc] at hh
  rw [mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_left hl (value_nonneg F hF _ _))

end
end ZilberPink.Spectrum.Tensor

/-!
## Convexity when moving one leg

Choose the splitting weight to equalize the two upper bounds.
Applying the split to arbitrary powers removes the factor of two.
-/

namespace ZilberPink.Spectrum
noncomputable section

theorem le_of_power_slack {a b C : ℝ} (h : ∀ n : ℕ, n*a ≤ n*b + C) : a ≤ b := by
  by_contra! hh
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (a-b))
  rw [div_lt_iff₀ (sub_pos.mpr hh), mul_sub] at hn
  linarith only [hn, h n]

private theorem log_convex {x y z t : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (bound : ∀ (n : ℕ) (c : ℝ), z^n ≤ y^n * Real.exp ((1-t)*c) + x^n * Real.exp (-t*c)) :
    Real.log z ≤ (1-t)*Real.log x + t*Real.log y := by
  apply le_of_power_slack (C := Real.log 2)
  intro n
  let c := n * (Real.log x - Real.log y)
  let u := n * ((1-t)*Real.log x + t*Real.log y)
  have h₁ : y^n * Real.exp ((1-t)*c) = Real.exp u := by
    rw [← Real.exp_log (pow_pos hy n), ← Real.exp_add, Real.log_pow]
    congr 1
    unfold c u
    ring
  have h₂ : x^n * Real.exp (-t*c) = Real.exp u := by
    rw [← Real.exp_log (pow_pos hx n), ← Real.exp_add, Real.log_pow]
    congr 1
    unfold c u
    ring
  have h := Real.log_le_log (pow_pos hz n) (bound n c)
  rw [h₁, h₂, ← mul_two, Real.log_pow, Real.log_mul (Real.exp_ne_zero _) (by norm_num), Real.log_exp] at h
  exact h

namespace Tensor
variable {ι τ : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] [Field K]
  (F : Tensor τ K →+* ℝ) (hF : MonotoneMap (· ≤ ·) F)
include hF

theorem log_value_update (x : Tensor ι K) (g : ι → τ) (p : ι) (a : τ)
    (h : wireDist F (g p) a = 0) :
    Real.log (value F (Function.update g p a) x) = Real.log (value F g x) := by
  refine Quotient.inductionOn x fun A => ?_
  have hm := log_transport_one F hF A g (Function.update g p a) p
    (fun i hi => (Function.update_of_ne hi _ _).symm)
  rw [Function.update_self, h, zero_mul, abs_nonpos_iff, sub_eq_zero] at hm
  exact hm.symm

/-- Interpolating one marked position bounds the logarithmic value by
the corresponding interpolation of the endpoint values. -/
theorem one_convex [Nonempty ι] [Nonempty τ] (x : Tensor ι K) (g : ι → τ) (p : ι) (a b : τ)
    (t : ℝ) (ha : wireDist F a (g p) = t * wireDist F a b)
    (hb : wireDist F (g p) b = (1-t) * wireDist F a b) :
    Real.log (value F g x) ≤
      (1-t) * Real.log (value F (Function.update g p a) x) +
      t * Real.log (value F (Function.update g p b) x) := by
  by_cases hx : x = 0
  · simp [hx]
  rcases (wireDist_laws F hF a b a).1.eq_or_lt with he | hd
  · rw [← he, mul_zero] at ha hb
    rw [(wireDist_laws F hF a (g p) a).2.2.1] at ha
    rw [log_value_update F hF x g p a ha, log_value_update F hF x g p b hb]
    exact le_of_eq (by ring)
  refine log_convex (value_pos F hF _ hx) (value_pos F hF _ hx) (value_pos F hF g hx) fun n c => ?_
  obtain ⟨u, v, w, hw, h⟩ := split_value F hF (x^n) p a b hd c
  obtain ⟨hl, _, hr⟩ := h g
  obtain ⟨h₁, h₂⟩ := hr t ha hb
  have bound := hl.trans (add_le_add h₁ h₂)
  simp only [value_pow] at bound
  exact le_of_mul_le_mul_right (bound.trans_eq (by ring)) hw

end Tensor
end
end ZilberPink.Spectrum
