import ZilberPink.FrameConjugatePlaces
import Mathlib.NumberTheory.NumberField.ProductFormula
import ZilberPink.LineApproxAbsolute

/-!
# Summing local bounds for a matrix and its inverse

Use the Euclidean operator norm at infinity and the largest entry
at a finite place. Normalize both contributions by the field degree.
-/

namespace ZilberPink.CauchyGate
open FrameTaylor NumberField
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {J : Type} [Fintype J] [DecidableEq J] {L : FieldOfConstants} [NumberField L]

/-- At a finite place use the largest of one and the absolute values
of all entries, including the inverse. -/
def finiteSize (V : Matrix J J L) (w : FinitePlace L) : ℝ :=
  ⨆ i : Option (J × J), i.elim 1 (fun p => max (w (V p.1 p.2)) (w (V⁻¹ p.1 p.2)))

theorem finiteSize_one_le (V : Matrix J J L) (w : FinitePlace L) :
    1 ≤ finiteSize V w := by
  let f (i : Option (J × J)) := i.elim 1 (fun p => max (w (V p.1 p.2)) (w (V⁻¹ p.1 p.2)))
  exact le_ciSup (Set.finite_range f).bddAbove none

private theorem nat_finprod (L : FieldOfConstants) [NumberField L] (N : ℕ) (hN : 0 < N) :
    ∏ᶠ v : FinitePlace L, v (N:L)⁻¹ = (N:ℝ)^(Module.finrank ℚ L) := by
  have hn : (N:L) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h := NumberField.prod_abs_eq_one (inv_ne_zero hn)
  simp_rw [map_inv₀,InfinitePlace.map_natCast] at h
  rw [Finset.prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq,inv_pow] at h
  simp_rw [map_inv₀]
  exact ((inv_mul_eq_one₀ (by positivity)).mp h).symm

/-- Log size of a matrix and its inverse. Finite places have the
product formula normalization. At infinity use the Euclidean operator
norm, counting a conjugate pair twice. -/
def operatorHeight (V : Matrix J J L) : ℝ :=
  ((∑ w : InfinitePlace L, (w.mult : ℝ) *
     max |Real.log ‖V.map w.embedding‖| |Real.log ‖(V⁻¹).map w.embedding‖|) +
   ∑ᶠ w : FinitePlace L, Real.log (finiteSize V w)) / (Module.finrank ℚ L : ℝ)

end
end ZilberPink.CauchyGate

namespace ZilberPink.CauchyGate
open FrameTaylor
noncomputable section
variable {L : FieldOfConstants}

/-- The centers and their inverse differences with the punctures. -/
def factors (p t : Finset L) : Finset L := t ∪ (p ×ˢ t).image (fun q => (q.1-q.2)⁻¹)

def scale (S : Finset L) (w : L → ℝ) : ℝ := ∏ x ∈ S, max (w x) 1

theorem scale_one_le (S : Finset L) (w : L → ℝ) : 1 ≤ scale S w :=
  Finset.one_le_prod fun _ _ => le_max_right _ _

theorem le_scale (S : Finset L) (w : L → ℝ) {x : L} (hx : x ∈ S) : w x ≤ scale S w := by
  classical
  unfold scale
  rw [← Finset.prod_erase_mul _ _ hx]
  exact (le_max_left ..).trans (le_mul_of_one_le_left (zero_le_one.trans (le_max_right ..))
    (scale_one_le (S.erase x) w))

theorem difference_mem {p t : Finset L} {x y : L} (hx : x ∈ p) (hy : y ∈ t) :
    (x-y)⁻¹ ∈ factors p t := Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩)

theorem center_mem {p t : Finset L} {x : L} (hx : x ∈ t) : x ∈ factors p t :=
  Finset.mem_union_left _ hx

end
end ZilberPink.CauchyGate

namespace ZilberPink.CauchyGate
open FrameTaylor NumberField Precision.LineApprox Real
noncomputable section
variable {L : FieldOfConstants} [NumberField L]

private theorem difference_height (x y : L) :
    absoluteHeight (x-y)⁻¹ ≤ log 2 + absoluteHeight x + absoluteHeight y := by
  have hd : (0:ℝ) < Module.finrank ℚ L := Nat.cast_pos.mpr Module.finrank_pos
  have h := div_le_div_of_nonneg_right (Height.logHeight₁_sub_le x y) hd.le
  simpa only [absoluteHeight, Height.logHeight₁_inv, NumberField.totalWeight_eq_finrank,
    add_div, mul_div_cancel_left₀ _ hd.ne'] using h

theorem factors_height_le (p t : Finset L) :
    ∑ x ∈ factors p t, absoluteHeight x ≤ (∑ x ∈ t, absoluteHeight x) +
      ∑ x ∈ p, ∑ y ∈ t, (log 2 + absoluteHeight x + absoluteHeight y) := by
  classical
  let f : L × L → L := fun q => (q.1-q.2)⁻¹
  let U := (p ×ˢ t).image f
  have hn (x : L) : 0 ≤ absoluteHeight x :=
    div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  calc
    _ ≤ (∑ x ∈ t, absoluteHeight x) + ∑ x ∈ U, absoluteHeight x := by
      change ∑ x ∈ t ∪ U, absoluteHeight x ≤ _
      rw [← Finset.sum_union_inter]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => hn x)
    _ ≤ (∑ x ∈ t, absoluteHeight x) + ∑ q ∈ p ×ˢ t, absoluteHeight (f q) :=
      add_le_add_right (Finset.sum_image_le_of_nonneg fun x _ => hn x) _
    _ ≤ _ := by
      rw [Finset.sum_product]
      exact add_le_add_right (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
        difference_height x y) _

omit [NumberField L] in
private theorem log_scale (S : Finset L) (w : L → ℝ) (hw : ∀ x, 0 ≤ w x) :
    log (scale S w) = ∑ x ∈ S, posLog (w x) := by
  rw [scale, Real.log_prod (fun x _ => (zero_lt_one.trans_le (le_max_right (w x) 1)).ne')]
  exact Finset.sum_congr rfl fun x _ => by rw [posLog_eq_log_max_one (hw x),max_comm]

private theorem support_height (x : L) :
    Function.HasFiniteSupport (fun v : FinitePlace L => posLog (v x)) := by
  by_cases hx : x = 0
  · simp [hx,Function.HasFiniteSupport]
  apply (FinitePlace.hasFiniteMulSupport hx).subset
  exact fun v hv h => hv (by simp [show v x = 1 from h])

theorem support_scale (S : Finset L) :
    Function.HasFiniteSupport (fun v : FinitePlace L => log (scale S v)) := by
  refine (S.finite_toSet.biUnion fun x _ => support_height x).subset ?_
  intro v hv
  by_contra hn
  apply hv
  change log (scale S v) = 0
  rw [log_scale S v v.val.nonneg]
  exact Finset.sum_eq_zero fun x hx => not_ne_iff.mp fun h => hn (Set.mem_iUnion₂.mpr ⟨x,hx,h⟩)

/-- The sum of the local log scales, with product-formula multiplicities,
equals the total unnormalized logarithmic height. -/
theorem scale_height (S : Finset L) :
    (∑ w : InfinitePlace L, (w.mult : ℝ) * log (scale S w)) +
      (∑ᶠ v : FinitePlace L, log (scale S v)) =
        (Module.finrank ℚ L : ℝ) * ∑ x ∈ S, absoluteHeight x := by
  have hi (w : InfinitePlace L) := log_scale S w w.val.nonneg
  have hf (v : FinitePlace L) := log_scale S v v.val.nonneg
  simp_rw [hi,hf,Finset.mul_sum]
  rw [Finset.sum_comm,finsum_sum_comm _ _ (fun x _ => support_height x),←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hd : (0:ℝ) < Module.finrank ℚ L := Nat.cast_pos.mpr Module.finrank_pos
  rw [← NumberField.logHeight₁_eq,absoluteHeight,mul_div_cancel₀ _ hd.ne']

end
end ZilberPink.CauchyGate

namespace ZilberPink.CauchyGate
open FrameTaylor NumberField Precision.LineApprox Real Function
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {L : FieldOfConstants} [NumberField L] {Q : ℕ}

private theorem nat_inv_one_le (hQ : 0 < Q) (v : FinitePlace L) : 1 ≤ (v (Q:L))⁻¹ :=
  (one_le_inv₀ (FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr hQ.ne'))).mpr
    (show IsNonarchimedean v.val from v.add_le).apply_natCast_le_one

private theorem nat_log_sum (hQ : 0 < Q) :
    (∑ᶠ v : FinitePlace L, log (v (Q:L))⁻¹) = (Module.finrank ℚ L : ℝ) * log (Q:ℝ) := by
  rw [← log_finprod (fun v => zero_lt_one.trans_le (nat_inv_one_le hQ v))]
  simp_rw [← map_inv₀]
  rw [nat_finprod L Q hQ,log_pow]

private theorem support_log {I : Type} {b : I → ℝ} (hb : HasFiniteMulSupport b) :
    HasFiniteSupport (fun i => log (b i)) :=
  hb.subset fun i hi he => hi (by simp [show b i = 1 from he])

variable {J : Type} [Fintype J] [DecidableEq J] (V : Matrix J J L)

private theorem finite_sum_le (S : Finset L) (hQ : 0 < Q) (b : FinitePlace L → ℝ)
    (hb : ∀ v, 1 ≤ b v) (hf : HasFiniteMulSupport b) (A B : ℕ)
    (hv : ∀ i j (v : FinitePlace L),
      let D := b v ^ A * (scale S v * (v (Q:L))⁻¹)^B
      v (V i j) ≤ D ∧ v (V⁻¹ i j) ≤ D) :
    (∑ᶠ v : FinitePlace L, log (finiteSize V v)) ≤
      A * (∑ᶠ v, log (b v)) + B * ((∑ᶠ v : FinitePlace L, log (scale S v)) +
        (Module.finrank ℚ L : ℝ) * log (Q:ℝ)) := by
  let f := fun v => (A:ℝ) * log (b v)
  let g := fun v : FinitePlace L => log (scale S v)
  let q := fun v : FinitePlace L => log (v (Q:L))⁻¹
  let u := fun v => (B:ℝ) * (g v + q v)
  have h (v : FinitePlace L) : log (finiteSize V v) ≤ f v + u v := by
    have hs := scale_one_le S v
    have hq := nat_inv_one_le hQ v
    have hb' := hb v
    have ht : 1 ≤ scale S v * (v (Q:L))⁻¹ := one_le_mul_of_one_le_of_one_le hs hq
    refine (log_le_log (zero_lt_one.trans_le (finiteSize_one_le V v))
      (show finiteSize V v ≤ b v ^ A * (scale S v * (v (Q:L))⁻¹)^B from ?_)).trans_eq ?_
    · apply ciSup_le
      rintro (_|⟨i,j⟩)
      · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb') (one_le_pow₀ ht)
      exact max_le (hv i j v).1 (hv i j v).2
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_mul (by positivity) (by positivity)]
  have hq : HasFiniteSupport q := by
    apply (finite_exceptions L Q hQ).subset
    exact fun v hv he => hv (by simp [q,show v (Q:L) = 1 from he])
  have hg : HasFiniteSupport g := support_scale S
  have h₁ : HasFiniteSupport f := HasFiniteSupport.mul_right (fun _ => (A:ℝ)) (support_log hf)
  have h₂ : HasFiniteSupport u := HasFiniteSupport.mul_right (fun _ => (B:ℝ)) (hg.add hq)
  have h₃ : HasFiniteSupport (fun v => log (finiteSize V v)) := by
    apply (h₁.add h₂).subset
    intro v hv he
    exact hv (le_antisymm ((h v).trans_eq he) (log_nonneg (finiteSize_one_le V v)))
  calc
    _ ≤ ∑ᶠ v, (f v + u v) := finsum_le_finsum' h₃ (h₁.add h₂) h
    _ = _ := by
      rw [finsum_add_distrib h₁ h₂]
      unfold f u
      rw [←mul_finsum,←mul_finsum,finsum_add_distrib hg hq,nat_log_sum hQ]


/-- The offsets enter only the term independent of the truncation
lengths. The other terms use normalized absolute heights. -/
theorem operator_height_le (S : Finset L) (hQ : 0 < Q)
    (E : InfinitePlace L → ℝ) (b : FinitePlace L → ℝ)
    (hE : ∀ w, 0 ≤ E w) (hb : ∀ v, 1 ≤ b v) (hf : HasFiniteMulSupport b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k d l : ℕ) {J : Type} [Fintype J] [DecidableEq J] (V : Matrix J J L),
      (∀ w : InfinitePlace L,
        let F := log 8 + 3 * (k:ℝ) * (E w + (4 * (d:ℝ) + 2 * (l:ℝ)) * log (8 * scale S w))
        |log ‖V.map w.embedding‖| ≤ F ∧ |log ‖(V⁻¹).map w.embedding‖| ≤ F) →
      (∀ i j (v : FinitePlace L),
        let G := b v ^ (6*k) * (scale S v * (v (Q:L))⁻¹)^(6*(d+l)*k)
        v (V i j) ≤ G ∧ v (V⁻¹ i j) ≤ G) →
      operatorHeight V ≤ log 8 + k*C + 12 * (k:ℝ) * ((d:ℝ) + l) *
        (log 8 + (∑ x ∈ S, absoluteHeight x) + log (Q:ℝ)) := by
  let D := (Module.finrank ℚ L : ℝ)
  have hD : 0 < D := Nat.cast_pos.mpr Module.finrank_pos
  let X := ∑ w : InfinitePlace L, (w.mult : ℝ) * E w
  let Y := ∑ᶠ v, log (b v)
  have hX : 0 ≤ X := Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (hE w)
  have hY : 0 ≤ Y := finsum_nonneg fun v => log_nonneg (hb v)
  refine ⟨(3*X + 6*Y)/D,by positivity,?_⟩
  intro k d l J _ _ V ha hv
  let A := ∑ w : InfinitePlace L, (w.mult : ℝ) * log (scale S w)
  let B := ∑ᶠ v : FinitePlace L, log (scale S v)
  let t := 12 * (k:ℝ) * ((d:ℝ) + l)
  have hi : (∑ w : InfinitePlace L, (w.mult : ℝ) *
      max |log ‖V.map w.embedding‖| |log ‖(V⁻¹).map w.embedding‖|) ≤
        D * (log 8 + t * log 8) + 3*k*X + t*A := by
    calc
      _ ≤ ∑ w : InfinitePlace L, ((w.mult:ℝ) * (log 8 + t * log 8) +
          3*k*((w.mult:ℝ)*E w) + t*((w.mult:ℝ)*log (scale S w))) := by
        refine Finset.sum_le_sum fun w _ => ?_
        have hs := scale_one_le S w
        have ht := mul_le_mul_of_nonneg_right
          (show 4*(d:ℝ) + 2*(l:ℝ) ≤ 4*((d:ℝ)+l) by linarith [Nat.cast_nonneg (α:=ℝ) l])
          (log_nonneg (show 1 ≤ 8 * scale S w by linarith))
        have h₁ := max_le (ha w).1 (ha w).2
        have h₂ := add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right ht (E w))
          (show 0 ≤ 3*(k:ℝ) by positivity)) (log 8)
        refine (mul_le_mul_of_nonneg_left (h₁.trans h₂) (Nat.cast_nonneg _)).trans_eq ?_
        rw [log_mul (by norm_num) (by positivity)]
        unfold t
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ←Finset.sum_mul, ←Finset.mul_sum,
          ←Finset.mul_sum, ←Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hv' := finite_sum_le V S hQ b hb hf (6*k) (6*(d+l)*k) hv
  have hB : 0 ≤ B := finsum_nonneg fun v => log_nonneg (scale_one_le S v)
  have hq : 0 ≤ log (Q:ℝ) := log_nonneg (by exact_mod_cast hQ)
  have hfi : (∑ᶠ v : FinitePlace L, log (finiteSize V v)) ≤ 6*k*Y + t*(B + D*log (Q:ℝ)) := by
    refine hv'.trans ?_
    push_cast
    refine add_le_add_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) _
    unfold t
    nlinarith only [mul_nonneg (show 0 ≤ (d:ℝ) + l by positivity) (Nat.cast_nonneg (α:=ℝ) k)]
  unfold operatorHeight
  apply (div_le_iff₀ hD).mpr
  have hs : A+B = D * ∑ x ∈ S, absoluteHeight x := scale_height S
  calc
    _ ≤ D * (log 8 + t * log 8) + 3*k*X + t*A + (6*k*Y + t*(B + D*log (Q:ℝ))) := add_le_add hi hfi
    _ = D * log 8 + k * (3*X + 6*Y) + t*(D*log 8 + (A+B) + D*log (Q:ℝ)) := by ring
    _ = _ := by rw [hs]; dsimp only [t]; field_simp

end
end ZilberPink.CauchyGate
