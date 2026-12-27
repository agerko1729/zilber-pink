import ZilberPink.BoundaryMatch.CuspRatios
import ZilberPink.BoundaryMatch.LeadingTerm
import ZilberPink.EllipticPeriods.Discriminant

/-!
# Two poles at a quadratic center with leading ratio one

At an exact match of the limiting periods, use the first nonzero
Taylor coefficient of the finite invariant. Quantitative separation
of the modular discriminant at the center bounds the closeness of a
normalized contact ratio to any fixed algebraic target, including
zero and infinity.
-/

/-! ## Lower bounds for linear forms in the CM discriminant -/

namespace ZilberPink.Legendre.CM.TwoPoles.Gap
open RatioLog
noncomputable section

/-- The exponent comes from separation of the CM discriminant. -/
def exponent : ℕ := 432
def growth (a k : ℕ) : ℝ := b (a*(k+1)^exponent)

theorem growth_one (a k : ℕ) : 1 ≤ growth a k := b_one _
theorem growth_pos (a k : ℕ) : 0 < growth a k := b_pos _
theorem growth_mono {a c : ℕ} (h : a ≤ c) (k : ℕ) : growth a k ≤ growth c k :=
  b_mono (Nat.mul_le_mul_right _ h)
theorem growth_mul (a c k : ℕ) : growth (a+c) k = growth a k * growth c k := by
  rw [growth, add_mul, b_add]; rfl
theorem growth_pow (a k n : ℕ) : growth (a*n) k = growth a k ^ n := by
  rw [growth, mul_right_comm, b_mul]; rfl
theorem growth_bound (a k : ℕ) : b (a*(k+1)) ≤ growth a k :=
  b_mono (Nat.mul_le_mul_left a (Nat.le_self_pow (by decide : exponent ≠ 0) (k+1)))
theorem exists_growth (M : ℝ) : ∃ a, ∀ k, M ≤ growth a k := by
  obtain ⟨a, ha⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (Filter.eventually_ge_atTop M)).exists
  exact ⟨a, fun k => ha.trans ((b_mono (Nat.le_mul_of_pos_right _ (by omega))).trans (growth_bound a k))⟩

variable {X : Type*} {k : X → ℕ} {f g : X → ℂ}

theorem norm_bound (hf : BitBound f k) : ∃ a, ∀ i, ‖f i‖ ≤ growth a (k i) := by
  obtain ⟨d, a, h⟩ := hf
  refine ⟨a, fun i => ?_⟩
  obtain ⟨K, hK, z, he, _, n, hn, _, hz⟩ := h i
  letI := hK
  have ht := hz.bound (algebraMap K ℂ)
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast] at ht
  change (n:ℝ)*‖(z:ℂ)‖ ≤ _ at ht
  rw [he] at ht
  exact (le_mul_of_one_le_left (norm_nonneg _) (Nat.one_le_cast.mpr hn)).trans (ht.trans (growth_bound _ _))

theorem nonzero_bound (hf : BitBound f k) : ∃ a, ∀ i, f i ≠ 0 → 1 ≤ growth a (k i)*‖f i‖ := by
  obtain ⟨a, ha⟩ := norm_bound ((BitBound.const isAlgebraic_one).div hf)
  refine ⟨a, fun i hn => ?_⟩
  apply (div_le_iff₀ (norm_pos_iff.mpr hn)).mp
  simpa only [norm_div, norm_one] using ha i

theorem disc_bound {u : ℂ} (hu : 0 < u.im) (hs : Andre.j u ∈ Andre.singular)
    (hf : BitBound f k) (hg : BitBound g k) :
    ∃ a, ∀ i, f i ≠ 0 ∨ g i ≠ 0 → 1 ≤ growth a (k i) * ‖f i - g i * Node.disc u‖ := by
  obtain ⟨c, hc⟩ := Schneider.ExpPeriod.discriminant_bound hu hs
  obtain ⟨a, ha⟩ := (hf.div hg).diagonal
  obtain ⟨d, hd⟩ := nonzero_bound hf
  obtain ⟨e, he⟩ := nonzero_bound hg
  let l := c*a^432
  refine ⟨max d (e+l), fun i hi => ?_⟩
  by_cases hn : g i = 0
  · rw [hn, zero_mul, sub_zero]
    exact (hd i (hi.resolve_right (not_not.mpr hn))).trans
      (mul_le_mul_of_nonneg_right (growth_mono (le_max_left ..) _) (norm_nonneg _))
  have hp := hc _ _ (ha i) 1 0 (by simpa using (one_le_pow₀ (by norm_num : (1:ℤ) ≤ 2)))
    (by simp) (by norm_num)
  have hr : (growth l (k i))⁻¹ ≤ ‖f i / g i - Node.disc u‖ := by
    simpa only [Int.cast_one, Int.cast_zero, zero_mul, sub_zero, one_pow, one_mul,
      mul_pow, growth, exponent, l, mul_assoc] using hp.le
  have ht : 1 ≤ growth l (k i)*‖f i / g i - Node.disc u‖ := by
    rw [←mul_inv_cancel₀ (growth_pos l (k i)).ne']
    exact mul_le_mul_of_nonneg_left hr (growth_pos _ _).le
  calc
    1 ≤ (growth e (k i)*‖g i‖) * (growth l (k i)*‖f i / g i - Node.disc u‖) :=
      one_le_mul_of_one_le_of_one_le (he i hn) ht
    _ = growth (e+l) (k i) * ‖f i - g i * Node.disc u‖ := by
      rw [growth_mul, mul_mul_mul_comm, ←norm_mul, mul_sub, mul_div_cancel₀ _ hn]
    _ ≤ _ := mul_le_mul_of_nonneg_right (growth_mono (le_max_right ..) _) (norm_nonneg _)

end
end ZilberPink.Legendre.CM.TwoPoles.Gap

/-! ## Expressing the CM separation factor in terms of the levels -/

namespace ZilberPink.Legendre.CM.TwoPoles.Gap
open private square_bound from ZilberPink.BoundaryMatch.Ordinary
noncomputable section

def cost (C : ℝ) (N : ℕ) := Real.exp (C*(1+Real.log (N:ℝ))^exponent)

theorem cost_pos (C : ℝ) (N : ℕ) : 0 < cost C N := Real.exp_pos _

theorem one_le_cost {C : ℝ} (hC : 0 ≤ C) (N : ℕ) : 1 ≤ cost C N := by
  unfold cost exponent
  apply Real.one_le_exp_iff.mpr
  positivity

theorem cost_add (A B : ℝ) (N : ℕ) : cost (A+B) N = cost A N * cost B N := by
  rw [cost, cost, cost, add_mul, Real.exp_add]

theorem cost_mul (k : ℕ) (C : ℝ) (N : ℕ) : cost (k*C) N = (cost C N)^k := by
  rw [cost, cost, mul_assoc, Real.exp_nat_mul]

theorem ordinary_le {C : ℝ} (hC : 0 ≤ C) {N : ℕ} (hn : 0 < N) : Ordinary.cost C N ≤ cost C N := by
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hC
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (Real.log_nonneg (Nat.one_le_cast.mpr hn))) (by decide)

theorem const_le_cost (B : ℝ) {N : ℕ} (hn : 0 < N) : B ≤ cost (|B|+2) N :=
  (Ordinary.const_le_cost B hn).trans (ordinary_le (by positivity) hn)

theorem budget (a : ℕ) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N → ∃ k, B*(N:ℝ)^2 ≤ (2:ℝ)^k ∧ growth a k ≤ cost C N := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A := (|B|+2)/Real.log 2
  have hA : 0 < A := by unfold A; positivity
  refine ⟨a*Real.log 2*(A+2)^exponent, by positivity, fun N hn => ?_⟩
  let t := 1 + Real.log (N:ℝ)
  have ht : 1 ≤ t := le_add_of_nonneg_right (Real.log_nonneg (Nat.one_le_cast.mpr hn))
  let k := ⌈A*t⌉₊
  have hk : A*t ≤ (k:ℝ) := Nat.le_ceil _
  have hk' : (↑(k+1):ℝ) ≤ (A+2)*t := by
    unfold k
    rw [Nat.cast_add, Nat.cast_one]
    have hh := Nat.ceil_lt_add_one (show 0 ≤ A*t by positivity)
    linarith only [hh, ht]
  have he (n : ℕ) : (2:ℝ)^n = Real.exp ((n:ℝ)*Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  refine ⟨k, (square_bound B hn).trans ?_, ?_⟩
  · rw [he, Real.exp_le_exp]
    rw [show A*t = (|B|+2)*t/Real.log 2 by unfold A; ring, div_le_iff₀ hl] at hk
    exact hk
  change (2:ℝ)^(a*(k+1)^exponent) ≤ Real.exp (_*t^exponent)
  rw [he, Real.exp_le_exp, Nat.cast_mul, Nat.cast_pow, mul_right_comm (a:ℝ),
    mul_assoc ((a:ℝ)*Real.log 2), ←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk' _) (by positivity)

end
end ZilberPink.Legendre.CM.TwoPoles.Gap

/-! ## Local perturbations with varying arithmetic coefficients -/

namespace ZilberPink.Legendre.CM.TwoPoles.Gap
open Filter RatioLog
open scoped Topology
noncomputable section
variable {X : Type*} {k : X → ℕ} {f g : X → ℂ → ℂ} {u : ℂ}

def LocalBound (f : X → ℂ → ℂ) (k : X → ℕ) (u : ℂ) : Prop :=
  ∃ a, ∀ᶠ p in 𝓝 u, ∀ i, ‖f i p‖ ≤ growth a (k i) ∧
    ‖f i p - f i u‖ ≤ growth a (k i)*‖p-u‖

private theorem growth_sum (a b : ℕ) :
    ∃ c, ∀ k, growth a k + growth b k ≤ growth c k := by
  obtain ⟨d, hd⟩ := exists_growth 2
  refine ⟨d + max a b, fun k => ?_⟩
  rw [growth_mul]
  calc
    _ ≤ 2 * growth (max a b) k := by
      rw [two_mul]
      exact add_le_add (growth_mono (le_max_left ..) _) (growth_mono (le_max_right ..) _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (hd k) (growth_pos _ _).le

namespace LocalBound

theorem bits {v : X → ℂ} (hv : BitBound v k) : LocalBound (fun i _ => v i) k u := by
  obtain ⟨a, ha⟩ := norm_bound hv
  exact ⟨a, Eventually.of_forall fun p i => ⟨ha i, by
    simp only [sub_self, norm_zero]; exact mul_nonneg (growth_pos _ _).le (norm_nonneg _)⟩⟩

theorem analytic {v : ℂ → ℂ} (hv : AnalyticAt ℂ v u) : LocalBound (fun _ => v) k u := by
  obtain ⟨C, hC⟩ := hv.differentiableAt.isBigO_sub.bound
  obtain ⟨a, ha⟩ := exists_growth (max C (‖v u‖+1))
  refine ⟨a, ?_⟩
  filter_upwards [hC, hv.continuousAt.norm.tendsto.eventually (gt_mem_nhds (lt_add_one _))] with p hp hp'
  exact fun i => ⟨hp'.le.trans ((le_max_right ..).trans (ha _)),
    hp.trans (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (ha _)) (norm_nonneg _))⟩

theorem add (hf : LocalBound f k u) (hg : LocalBound g k u) :
    LocalBound (fun i p => f i p + g i p) k u := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  obtain ⟨c, hc⟩ := growth_sum a b
  refine ⟨c, ?_⟩
  filter_upwards [ha, hb] with p h₁ h₂ i
  refine ⟨(norm_add_le ..).trans ((add_le_add (h₁ i).1 (h₂ i).1).trans (hc _)), ?_⟩
  change ‖f i p + g i p - (f i u + g i u)‖ ≤ _
  rw [add_sub_add_comm]
  refine (norm_add_le ..).trans ((add_le_add (h₁ i).2 (h₂ i).2).trans ?_)
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right (hc _) (norm_nonneg _)

theorem neg (hf : LocalBound f k u) : LocalBound (fun i p => -f i p) k u := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨a, ?_⟩
  filter_upwards [ha] with p h i
  simpa only [norm_neg, neg_sub_neg, norm_sub_rev (f i u)] using h i

theorem sub (hf : LocalBound f k u) (hg : LocalBound g k u) :
    LocalBound (fun i p => f i p - g i p) k u := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : LocalBound f k u) (hg : LocalBound g k u) :
    LocalBound (fun i p => f i p * g i p) k u := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  obtain ⟨c, hc⟩ := growth_sum (a+b) (a+b)
  have h₀ := mem_of_mem_nhds hb
  refine ⟨c, ?_⟩
  filter_upwards [ha, hb] with p h₁ h₂ i
  have h := hc (k i)
  rw [growth_mul] at h
  let A := growth a (k i)
  let B := growth b (k i)
  have hA : 0 ≤ A := (growth_pos _ _).le
  have hB : 0 ≤ B := (growth_pos _ _).le
  constructor
  · change ‖f i p * g i p‖ ≤ _
    rw [norm_mul]
    exact (mul_le_mul (h₁ i).1 (h₂ i).1 (norm_nonneg _) hA).trans
      ((le_add_of_nonneg_right (mul_nonneg hA hB)).trans h)
  change ‖f i p * g i p - f i u * g i u‖ ≤ _
  rw [show f i p * g i p - f i u * g i u = f i p * (g i p-g i u) + (f i p-f i u) * g i u by ring]
  refine (norm_add_le ..).trans ?_
  simp only [norm_mul]
  calc
    _ ≤ A * (B * ‖p-u‖) + (A * ‖p-u‖) * B :=
      add_le_add (mul_le_mul (h₁ i).1 (h₂ i).2 (norm_nonneg _) hA)
        (mul_le_mul (h₁ i).2 (h₀ i).1 (norm_nonneg _) (mul_nonneg hA (norm_nonneg _)))
    _ = (A*B+A*B)*‖p-u‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (norm_nonneg _)

theorem pow (hf : LocalBound f k u) (n : ℕ) : LocalBound (fun i p => f i p ^ n) k u := by
  induction n with
  | zero => simpa only [pow_zero] using analytic (k := k) (u := u) (v := fun _ => 1) analyticAt_const
  | succ n ih => simpa only [pow_succ] using ih.mul hf

/-- Transfer a central gap to any local approximate zero. -/
theorem transfer (hf : LocalBound f k u) (a b : ℕ) :
    ∃ d, ∀ᶠ p in 𝓝 u, ∀ i ε, 1 ≤ growth a (k i)*‖f i u‖ → ‖f i p‖ ≤ growth b (k i)*ε →
      1 ≤ growth d (k i)*max ε ‖p-u‖ := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := growth_sum b c
  refine ⟨a+d, ?_⟩
  filter_upwards [hc] with p hp i ε h₁ h₂
  rw [growth_mul, mul_assoc]
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (growth_pos _ _).le)
  calc
    ‖f i u‖ ≤ ‖f i p‖ + ‖f i p-f i u‖ := by
      rw [norm_sub_rev]
      linarith only [norm_sub_norm_le (f i u) (f i p)]
    _ ≤ growth b (k i)*ε + growth c (k i)*‖p-u‖ := add_le_add h₂ (hp i).2
    _ ≤ (growth b (k i) + growth c (k i))*max ε ‖p-u‖ := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) (growth_pos _ _).le)
        (mul_le_mul_of_nonneg_left (le_max_right ..) (growth_pos _ _).le)
    _ ≤ _ := mul_le_mul_of_nonneg_right (hd _) ((norm_nonneg _).trans (le_max_right ..))

end LocalBound
end
end ZilberPink.Legendre.CM.TwoPoles.Gap

/-!
## The quadratic numerator of a weighted difference of periods

A nonconstant integer quadratic cannot have a multiple root off the
real axis. This property lets us cancel the central displacement
before comparing the two leading coefficients.
-/

namespace ZilberPink.Legendre.CM.TwoPoles.Gap
open RatioLog Coordinates.UpperCharts
open private Sample from ZilberPink.BoundaryMatch.CuspRatios
noncomputable section

def coeff (m n : ℕ) (s : Sample) (i j : Fin 2) : ℤ :=
  (m:ℤ)*(Sample.A s) 0 i*(Sample.B s) 1 j - (Sample.A s) 1 i*((n:ℤ)*(Sample.B s) 0 j + (Sample.l s)*(Sample.B s) 1 j)

def quad (m n : ℕ) (s : Sample) (p : ℂ) : ℂ :=
  (coeff m n s 0 0:ℂ)*p^2 + ((coeff m n s 0 1:ℂ) + coeff m n s 1 0)*p + coeff m n s 1 1

def slope (m n : ℕ) (u : ℂ) (s : Sample) (p : ℂ) : ℂ :=
  (coeff m n s 0 0:ℂ)*(p+u) + ((coeff m n s 0 1:ℂ) + coeff m n s 1 0)

def den (s : Sample) (p : ℂ) : ℂ := row (Sample.A s) p 1 * row (Sample.B s) p 1

theorem quad_eq {s : Sample} (m n : ℕ) {p w v : ℂ} (ha : row (Sample.A s) p 1 ≠ 0)
    (hb : row (Sample.B s) p 1 ≠ 0) (hw : frac (Sample.A s) p = w) (hv : frac (Sample.B s) p = v) :
    quad m n s p = ((m:ℂ)*w - n*v - (Sample.l s)) * den s p := by
  calc
    _ = (m:ℂ)*row (Sample.A s) p 0*row (Sample.B s) p 1 - (n:ℂ)*row (Sample.B s) p 0*row (Sample.A s) p 1 - (Sample.l s)*den s p := by
      unfold quad coeff den row
      push_cast
      ring
    _ = _ := by rw [(div_eq_iff ha).mp hw, (div_eq_iff hb).mp hv]; unfold den; ring

theorem quad_sub (m n : ℕ) (s : Sample) (u p : ℂ) :
    quad m n s p - quad m n s u = slope m n u s p * (p-u) := by unfold quad slope; ring

theorem slope_ne {m n : ℕ} {s : Sample} {u p : ℂ} (hu : 0 < u.im)
    (h₀ : quad m n s u = 0) (h₁ : quad m n s p ≠ 0) : slope m n u s u ≠ 0 := by
  intro he
  have hi := congrArg Complex.im he
  simp only [slope, Complex.mul_im, Complex.add_im, Complex.intCast_im, Complex.intCast_re,
    Complex.zero_im, zero_mul, add_zero] at hi
  have hz : coeff m n s 0 0 = 0 := Int.cast_eq_zero.mp
    ((mul_eq_zero.mp hi).resolve_right (add_pos hu hu).ne')
  have ht : slope m n u s p = slope m n u s u := by simp only [slope, hz, Int.cast_zero, zero_mul]
  have hd := quad_sub m n s u p
  rw [h₀, sub_zero, ht, he, zero_mul] at hd
  exact h₁ hd

/-- Central arithmetic size and local variation of a family of expressions. -/
structure Estimate (f : Sample → ℂ → ℂ) (u : ℂ) : Prop where
  bits : BitBound (fun s => f s u) Sample.k
  varies : LocalBound f Sample.k u

namespace Estimate

variable {u : ℂ} {f g : Sample → ℂ → ℂ}

theorem fixed {f : Sample → ℂ} (hf : BitBound f Sample.k) : Estimate (fun i _ => f i) u :=
  ⟨hf, LocalBound.bits hf⟩

theorem arg (hu : IsAlgebraic ℚ u) : Estimate (fun _ p => p) u :=
  ⟨BitBound.const hu, LocalBound.analytic analyticAt_id⟩

theorem add (hf : Estimate f u) (hg : Estimate g u) : Estimate (fun i p => f i p + g i p) u :=
  ⟨hf.bits.add hg.bits, hf.varies.add hg.varies⟩

theorem mul (hf : Estimate f u) (hg : Estimate g u) : Estimate (fun i p => f i p * g i p) u :=
  ⟨hf.bits.mul hg.bits, hf.varies.mul hg.varies⟩

theorem pow (hf : Estimate f u) (n : ℕ) : Estimate (fun i p => f i p ^ n) u :=
  ⟨hf.bits.pow n, hf.varies.pow n⟩

theorem denominator (hu : IsAlgebraic ℚ u) : Estimate den u := by
  have hr (M : Sample → MatZ) (hh : ∀ s i j, |M s i j| ≤ 2^(Sample.k s)) :
      Estimate (fun s p => row (M s) p 1) u := by
    have h (j : Fin 2) := fixed (u:=u) (BitBound.int (fun s => M s 1 j) (fun s => hh s 1 j))
    exact ((h 0).mul (arg hu)).add (h 1)
  exact (hr Sample.A Sample.a_size).mul (hr Sample.B Sample.b_size)

theorem coefficient (m n : ℕ) (i j : Fin 2) :
    Estimate (fun s _ => (coeff m n s i j:ℂ)) u := by
  apply fixed
  have hn (t : ℕ) : BitBound (fun _ : Sample => (t:ℂ)) Sample.k :=
    BitBound.const (by simpa using isAlgebraic_algebraMap (A:=ℂ) (t:ℚ))
  have ha (a : Fin 2) := BitBound.int (fun s : Sample => (Sample.A s) a i) (fun s => (Sample.a_size s) a i)
  have hb (b : Fin 2) := BitBound.int (fun s : Sample => (Sample.B s) b j) (fun s => (Sample.b_size s) b j)
  have hl := BitBound.int Sample.l Sample.l_size
  simpa only [coeff, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_natCast] using
    (((hn m).mul (ha 0)).mul (hb 1)).sub ((ha 1).mul (((hn n).mul (hb 0)).add (hl.mul (hb 1))))

theorem quadratic (hu : IsAlgebraic ℚ u) (m n : ℕ) : Estimate (quad m n) u := by
  let h := coefficient (u:=u) m n
  exact (((h 0 0).mul ((arg hu).pow 2)).add (((h 0 1).add (h 1 0)).mul (arg hu))).add (h 1 1)

theorem secant (hu : IsAlgebraic ℚ u) (m n : ℕ) : Estimate (slope m n u) u := by
  let h := coefficient (u:=u) m n
  exact ((h 0 0).mul ((arg hu).add (fixed (BitBound.const hu)))).add ((h 0 1).add (h 1 0))

end Estimate
end
end ZilberPink.Legendre.CM.TwoPoles.Gap

/-!
## Cancelling a common factor at a CM period

For nearby simultaneous returns, the affine comparison of the two
periods has an integer quadratic numerator. If it already vanishes
at the center, it does so to exactly first order. Cancel this zero
against the local equation for the modular invariant. The remaining
linear form in the CM discriminant has algebraic coefficients.
-/

namespace ZilberPink.Legendre.CM.TwoPoles.Gap
open RatioLog Filter
open scoped Topology
open private Sample from ZilberPink.BoundaryMatch.CuspRatios
noncomputable section

private theorem scale_iff {a b x y t : ℂ} {ε : ℝ} (ht : t ≠ 0) :
    ‖a*(t*x) - b*(t*y)‖ ≤ ε * max ‖t*x‖ ‖t*y‖ ↔ ‖a*x-b*y‖ ≤ ε * max ‖x‖ ‖y‖ := by
  rw [show a*(t*x) - b*(t*y) = t*(a*x-b*y) by ring, norm_mul, norm_mul, norm_mul,
    ←mul_max_of_nonneg _ _ (norm_nonneg t), mul_left_comm ε, mul_le_mul_iff_right₀ (norm_pos_iff.mpr ht)]

private theorem rescale {a b η D S h T F : ℂ} {ε : ℝ} (hh : h ≠ 0) (hD : D ≠ 0)
    (hη : η * D = S*h) (hT : T = (Node.κ*h)^6*F)
    (hr : ‖a*(Node.κ*η)^6 - b*T‖ ≤ ε * max ‖(Node.κ*η)^6‖ ‖T‖) :
    ‖a*S^6 - b*(D^6*F)‖ ≤ ε * max ‖S^6‖ ‖D^6*F‖ := by
  have hd := (scale_iff (pow_ne_zero 6 hD)).mpr hr
  have he : D^6*(Node.κ*η)^6 = (Node.κ*h)^6*S^6 := by
    rw [←mul_pow, ←mul_pow, mul_left_comm D, mul_comm D η, hη, mul_comm S h, mul_assoc]
  rw [he, hT, mul_left_comm (D^6)] at hd
  exact (scale_iff (pow_ne_zero _ (mul_ne_zero Node.κ_ne hh))).mp hd

private theorem constant_gap {u : ℂ} (halg : IsAlgebraic ℚ u) (m n : ℕ) (K : ℝ) :
    ∃ d, ∀ᶠ p in 𝓝 u, ∀ (s : Sample) (η : ℂ) (ε : ℝ), 0 ≤ ε →
      quad m n s u ≠ 0 → quad m n s p = η * den s p → ‖η‖ ≤ K*ε →
      1 ≤ growth d (Sample.k s) * max ε ‖p-u‖ := by
  have hQ := Estimate.quadratic halg m n
  obtain ⟨a, ha⟩ := nonzero_bound hQ.bits
  obtain ⟨b, hb⟩ := (Estimate.denominator halg).varies
  obtain ⟨c, hc⟩ := exists_growth K
  obtain ⟨d, hd⟩ := hQ.varies.transfer a (b+c)
  refine ⟨d, ?_⟩
  filter_upwards [hb, hd] with p h₁ h₂ s η ε hε hQ₀ he hη
  apply h₂ s ε (ha s hQ₀)
  rw [he, norm_mul, growth_mul, mul_comm ‖η‖, mul_assoc]
  exact mul_le_mul (h₁ s).1 (hη.trans (mul_le_mul_of_nonneg_right (hc _) hε))
    (norm_nonneg _) (growth_pos _ _).le

private theorem leading_gap {u a b c : ℂ} {F : ℂ → ℂ} (hu : 0 < u.im)
    (hs : Andre.j u ∈ Andre.singular) (halg : IsAlgebraic ℚ u)
    (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) (hab : a ≠ 0 ∨ b ≠ 0)
    (hc : IsAlgebraic ℚ c) (hc' : c ≠ 0) (hF : AnalyticAt ℂ F u) (hF₀ : F u = c * Node.disc u)
    (m n : ℕ) :
    ∃ d, ∀ᶠ p in 𝓝 u, ∀ (s : Sample) (ε : ℝ), 0 ≤ ε → slope m n u s u ≠ 0 → den s u ≠ 0 →
      ‖a*(slope m n u s p)^6 - b*((den s p)^6*F p)‖ ≤
        ε * max ‖(slope m n u s p)^6‖ ‖(den s p)^6*F p‖ →
      1 ≤ growth d (Sample.k s) * max ε ‖p-u‖ := by
  let X := fun s p => (slope m n u s p)^6
  let Y := fun s p => (den s p)^6
  let R := fun s p => a*X s p - b*(Y s p*F p)
  have hX : Estimate X u := (Estimate.secant halg m n).pow 6
  have hY : Estimate Y u := (Estimate.denominator halg).pow 6
  have hZ := hY.varies.mul (LocalBound.analytic hF)
  have hR : LocalBound R Sample.k u :=
    ((LocalBound.bits (BitBound.const ha)).mul hX.varies).sub
      ((LocalBound.bits (BitBound.const hb)).mul hZ)
  obtain ⟨i, hi⟩ := disc_bound hu hs ((BitBound.const ha).mul hX.bits)
    (((BitBound.const hb).mul hY.bits).mul (BitBound.const hc))
  obtain ⟨j, hj⟩ := hX.varies
  obtain ⟨k, hk⟩ := hZ
  obtain ⟨d, hd⟩ := hR.transfer i (max j k)
  refine ⟨d, ?_⟩
  filter_upwards [hj, hk, hd] with p h₁ h₂ h₃ s ε hε hS hD hq
  apply h₃ s ε
  · have hh : a*X s u ≠ 0 ∨ (b*Y s u)*c ≠ 0 := hab.imp
      (fun h => mul_ne_zero h (pow_ne_zero _ hS))
      (fun h => mul_ne_zero (mul_ne_zero h (pow_ne_zero _ hD)) hc')
    simpa only [R, hF₀, mul_assoc] using hi s hh
  rw [mul_comm (growth _ _)]
  exact hq.trans (mul_le_mul_of_nonneg_left (max_le
    ((h₁ s).1.trans (growth_mono (le_max_left ..) _))
    ((h₂ s).1.trans (growth_mono (le_max_right ..) _))) hε)

/-- Relative approximation at exponent six on the cusp side and
complementary exponent `e` at the CM point forces a gap. -/
theorem local_gap {u a b c : ℂ} {F : ℂ → ℂ} {e : ℕ} (hu : 0 < u.im)
    (hs : Andre.j u ∈ Andre.singular) (halg : IsAlgebraic ℚ u)
    (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) (hab : a ≠ 0 ∨ b ≠ 0)
    (hc : IsAlgebraic ℚ c) (hc' : c ≠ 0) (hF : AnalyticAt ℂ F u) (hF₀ : F u = c * Node.disc u)
    (hJ : ∀ᶠ p in 𝓝 u, (Andre.j p - Andre.j u)^e = (Node.κ*(p-u))^6 * F p)
    (m n : ℕ) (K : ℝ) :
    ∃ d, ∀ᶠ p in 𝓝 u, ∀ (s : Sample) (η : ℂ) (ε : ℝ), 0 ≤ ε → η ≠ 0 →
      den s u ≠ 0 → den s p ≠ 0 → quad m n s p = η * den s p → ‖η‖ ≤ K*ε →
      ‖a*(Node.κ*η)^6 - b*(Andre.j p - Andre.j u)^e‖ ≤
        ε * max ‖(Node.κ*η)^6‖ ‖(Andre.j p - Andre.j u)^e‖ →
      1 ≤ growth d (Sample.k s) * max ε ‖p-u‖ := by
  obtain ⟨i, hi⟩ := constant_gap halg m n K
  obtain ⟨j, hj⟩ := leading_gap hu hs halg ha hb hab hc hc' hF hF₀ m n
  refine ⟨max i j, ?_⟩
  filter_upwards [hi, hj, hJ] with p h₁ h₂ h₃ s η ε hε hη hD₀ hD he hd hr
  by_cases hz : quad m n s u = 0
  · have hQ : quad m n s p ≠ 0 := he.symm ▸ mul_ne_zero hη hD
    have hh := quad_sub m n s u p
    rw [hz, sub_zero, he] at hh
    have hne : p-u ≠ 0 := by
      intro hn
      rw [sub_eq_zero.mp hn] at hQ
      exact hQ hz
    have h := h₂ s ε hε (slope_ne hu hz hQ) hD₀ (rescale hne hD hh h₃ hr)
    exact h.trans (mul_le_mul_of_nonneg_right (growth_mono (le_max_right ..) _) (by positivity))
  exact (h₁ s η ε hε hz he hd).trans
    (mul_le_mul_of_nonneg_right (growth_mono (le_max_left ..) _) (by positivity))

end
end ZilberPink.Legendre.CM.TwoPoles.Gap

/-! ## Separation in terms of periods and isogeny levels -/

namespace ZilberPink.Legendre.CM.TwoPoles.Gap
open Coordinates.UpperCharts Filter
open scoped Topology
open private Sample from ZilberPink.BoundaryMatch.CuspRatios
open private affine_match from ZilberPink.BoundaryMatch.CuspGap
open private region region_open region_large from ZilberPink.PlaneCurves.Separation
noncomputable section

theorem period_gap {u : ℂ} (hu : 0 < u.im) (hq : QuadraticSlope u) (m n : ℕ) (hn : 0 < n)
    {K : ℝ} (hK : 1 ≤ K) :
    ∃ e : ℕ, e ∣ 6 ∧ ∀ {a b : ℂ}, IsAlgebraic ℚ a → IsAlgebraic ℚ b → (a ≠ 0 ∨ b ≠ 0) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in 𝓝 u, ∀ {w v : ℂ} {M N : ℕ} {ε : ℝ},
      1 ≤ w.im → 1 ≤ v.im → |w.re| ≤ 1 → |v.re| ≤ 1 → 0 < M → 0 < N → 0 ≤ ε →
      Correspondence M (Andre.j p) (Andre.j w) → Correspondence N (Andre.j p) (Andre.j v) →
      ¬ Correspondence (m*n) (Andre.j w) (Andre.j v) →
      ∀ (l : ℤ), |(l:ℝ)| ≤ K → ∀ η : ℂ, η = (m:ℂ)*w-n*v-l → ‖η‖ ≤ K*ε →
      ‖a*(Node.κ*η)^6 - b*(Andre.j p - Andre.j u)^e‖ ≤
        ε * max ‖(Node.κ*η)^6‖ ‖(Andre.j p - Andre.j u)^e‖ →
      1 ≤ cost C (max M N) * max ε ‖p-u‖ := by
  have hs : Andre.j u ∈ Andre.singular := ⟨u, ⟨hu, hq⟩, rfl⟩
  have hj : IsIntegral ℚ (Andre.j u) := (PoleLimits.singular_integral hs).tower_top
  obtain ⟨e, _, he, c, hc, hc', F, hF, hF₀, hJ⟩ := Node.exists_leading hu hj.isAlgebraic
  refine ⟨e, he, fun ha hb hab => ?_⟩
  obtain ⟨d, hd⟩ := local_gap hu hs (Disk.slope_alg hq) ha hb hab hc' hc hF hF₀ hJ m n K
  obtain ⟨T, hT, huT⟩ := ((eventually_ge_atTop (1:ℝ)).and (region_large hu)).exists
  obtain ⟨L, hL, hsize⟩ := cusp_matrix_bound hT
  obtain ⟨C, hC, hbound⟩ := budget d (max L K)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hd, (region_open T).mem_nhds huT] with p hgap hp
  intro w v M N ε hw hv hw' hv' hM hN hε hmw hnv hno l hl η hη hsmall hr
  have hp' : 0 < p.im := pos_of_mul_pos_left (zero_lt_one.trans hp.2) (by positivity)
  obtain ⟨A, hA, hwA⟩ := (correspondence_iff_frac hM hp' (zero_lt_one.trans_le hw)).mp hmw
  obtain ⟨B, hB, hvB⟩ := (correspondence_iff_frac hN hp' (zero_lt_one.trans_le hv)).mp hnv
  have hη' : η ≠ 0 := fun h => hno (affine_match (zero_lt_one.trans_le hw) hn l (hη.symm.trans h))
  let H := max M N
  have hH : 0 < H := hM.trans_le (le_max_left ..)
  have hH' : 1 ≤ (H:ℝ) := Nat.one_le_cast.mpr hH
  have hh : (H:ℝ) ≤ (H:ℝ)^2 := le_self_pow₀ hH' (by decide)
  obtain ⟨k, hk, hg⟩ := hbound H hH
  have hz (z : ℤ) (h : |(z:ℝ)| ≤ max L K*(H:ℝ)^2) : |z| ≤ 2^k := by exact_mod_cast h.trans hk
  have hsize' {i : ℕ} (hi : i ≤ H) : L*i ≤ max L K*(H:ℝ)^2 :=
    mul_le_mul (le_max_left ..) ((Nat.cast_le.mpr hi).trans hh) (by positivity) (by positivity)
  have hl' : K ≤ max L K*(H:ℝ)^2 :=
    (le_max_right ..).trans (le_mul_of_one_le_right (by positivity) (hH'.trans hh))
  let s : Sample := Sample.mk k A B l
    (fun i j => hz _ ((hsize hp hw hw' hM hA hwA i j).trans (hsize' (le_max_left ..))))
    (fun i j => hz _ ((hsize hp hv hv' hN hB hvB i j).trans (hsize' (le_max_right ..))))
    (hz _ (hl.trans hl'))
  have hA' : 0 < A.det := hA.symm ▸ Int.natCast_pos.mpr hM
  have hB' : 0 < B.det := hB.symm ▸ Int.natCast_pos.mpr hN
  have hD {q : ℂ} (h : 0 < q.im) : den s q ≠ 0 := mul_ne_zero (row_ne hA' h) (row_ne hB' h)
  have hQ : quad m n s p = η*den s p := by
    rw [hη]
    exact quad_eq (s:=s) m n (row_ne hA' hp') (row_ne hB' hp') hwA hvB
  exact (hgap s η ε hε hη' (hD hu) (hD hp') hQ hsmall hr).trans
    (mul_le_mul_of_nonneg_right hg (by positivity))

end
end ZilberPink.Legendre.CM.TwoPoles.Gap

/-!
## Two poles with leading ratio one and a CM center

Exclude the fixed correspondence forced by an exact affine
relation of the cusp periods. For a single exponent dividing
six, simultaneous returns are quantitatively separated from
contact of algebraic projective ratio. The formulation also
covers limiting ratios zero and infinity.
-/

namespace ZilberPink.Legendre.CM.TwoPoles
open Filter Gap
open scoped Topology
open private power_bound from ZilberPink.PlaneCurves.Separation
noncomputable section

theorem cm_contact_separation_at {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) (h₀ : u 0 = 1)
    (hj : ∀ᶠ s in 𝓝 0, ∀ z : ℂ, 0 < z.im → Node.q z = s * u s → Andre.j z = s⁻¹)
    {b : ℂ} (hb : b ∈ Andre.singular) {m n : ℕ} (hn : 0 < n) :
    ∃ e : ℕ, e ∣ 6 ∧ ∀ {A B : ℂ}, IsAlgebraic ℚ A → IsAlgebraic ℚ B → (A ≠ 0 ∨ B ≠ 0) →
      ∃ C : ℝ, 1 ≤ C ∧ ∀ {x y z : ℂ} {M N : ℕ} {ε : ℝ}, x ≠ 0 → y ≠ 0 → 0 < M → 0 < N →
        Correspondence M z x → Correspondence N z y → ¬ Correspondence (m*n) x y →
        ‖x⁻¹‖ ≤ ε → ‖y⁻¹‖ ≤ ε → ‖z-b‖ ≤ ε → ‖y^n/x^m-1‖ ≤ ε →
        ‖A*(cuspTerm u m n x y)^6 - B*(z-b)^e‖ ≤ ε * max ‖(cuspTerm u m n x y)^6‖ ‖(z-b)^e‖ →
        1 ≤ Real.exp (C*(1+Real.log (↑(max M N):ℝ))^Gap.exponent)*ε := by
  obtain ⟨t, ⟨ht, hq⟩, rfl⟩ := hb
  obtain ⟨δ, K, hδ, hK, hcusp⟩ := cusp_log_general hu h₀ hj m n (R:=1) one_ne_zero
  obtain ⟨e, he, hg⟩ := Gap.period_gap ht hq m n hn hK
  refine ⟨e, he, ?_⟩
  intro A B hA hB hAB
  obtain ⟨L, hL, hgap⟩ := hg hA hB hAB
  obtain ⟨k, U, hU, hlift⟩ := j_lift ht
  obtain ⟨r, hr, hl⟩ := Metric.eventually_nhds_iff.mp (hlift _ hgap)
  let R := min r (min 1 δ)
  have hR : 0 < R := lt_min hr (lt_min zero_lt_one hδ)
  let F := max R⁻¹ (max 1 U)
  let C := (↑(1+k):ℝ)*L + (|F|+2)
  refine ⟨C, by unfold C; linarith [abs_nonneg F, mul_nonneg (Nat.cast_nonneg (1+k)) hL], ?_⟩
  intro x y z M N ε hx hy hM hN hm' hn' hxy hx' hy' hz hrat hcontact
  let H := max M N
  have hH : 0 < H := hM.trans_le (le_max_left ..)
  have hd : 0 ≤ ε := (norm_nonneg _).trans hx'
  have hc : cost C H = (cost L H)^(1+k) * cost (|F|+2) H := by unfold C; rw [cost_add, cost_mul]
  have hf := const_le_cost F hH
  change 1 ≤ cost C H*ε
  by_cases hs : ε < R
  swap
  · have hi : R⁻¹ ≤ cost C H := by
      rw [hc]
      exact ((le_max_left ..).trans hf).trans
        (le_mul_of_one_le_left (cost_pos _ _).le (one_le_pow₀ (one_le_cost hL H)))
    rw [←inv_mul_cancel₀ hR.ne']
    exact mul_le_mul hi (le_of_not_gt hs) hR.le (cost_pos _ _).le
  have h₁ : ε ≤ 1 := (hs.le.trans (min_le_right ..)).trans (min_le_left ..)
  have hz' : dist z (Andre.j t) < r := by
    rw [dist_eq_norm]; exact (hz.trans_lt hs).trans_le (min_le_left ..)
  obtain ⟨p, hp, _, hzp, hp₁, hp₂⟩ := hl hz'
  obtain ⟨w, v, hxw, hyv, hw, hv, hrw, hrv, l, hl', hlt, hlog⟩ := hcusp hx hy hx' hy' hrat
    ((hs.le.trans (min_le_right ..)).trans (min_le_right ..))
  simp only [Complex.log_one, zero_div, sub_zero, zero_add, one_mul] at hlt hlog
  rw [←hzp, ←hxw] at hm'
  rw [←hzp, ←hyv] at hn'
  rw [←hxw, ←hyv] at hxy
  unfold cuspTerm at hcontact
  rw [←hlog, ←hzp] at hcontact
  have hq' := hp hw hv hrw hrv hM hN hd hm' hn' hxy l hl' _ rfl hlt hcontact
  have hpow := power_bound hd (norm_nonneg _) hd hd zero_le_one (cost_pos L H).le
    h₁ hp₁ (show ε^1 ≤ 1*ε by simp) (hp₂.trans (mul_le_mul_of_nonneg_left hz hU.le)) hq'
  rw [max_self] at hpow
  rw [hc]
  exact hpow.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((le_max_right ..).trans hf) (pow_nonneg (cost_pos _ _).le _)) hd)

end
end ZilberPink.Legendre.CM.TwoPoles
