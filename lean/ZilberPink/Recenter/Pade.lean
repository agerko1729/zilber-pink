import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.PowerSeries.Basic
import ZilberPink.FlagJets.Preservation
import Mathlib.Analysis.Analytic.IteratedFDeriv

/-!
# Padé frames and their derivatives
-/

/-!
## A Padé frame for a ramified projective curve

Coefficients are Taylor coefficients, including the factorial denominator.
The two columns record the leading and constant terms of the Padé pair.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter.Pade

open Matrix Finset
noncomputable section

def K (k : ℕ) (c : ℕ → ℂ) : Mat k := fun i j => c (k + i.val - j.val)

def rhs (k : ℕ) (c : ℕ → ℂ) : Vec k := fun i => -c (k + i.val + 1)

def solution (k : ℕ) (c : ℕ → ℂ) : Vec k := (K k c)⁻¹ *ᵥ rhs k c

def extend {k : ℕ} (z : ℂ) (v : Vec k) : ℕ → ℂ
  | 0 => z
  | n+1 => if h : n < k then v ⟨n, h⟩ else 0

def q (k : ℕ) (c : ℕ → ℂ) := extend 1 (solution k c)

def conv (u v : ℕ → ℂ) (n : ℕ) : ℂ := ∑ i ∈ range (n+1), u i * v (n-i)

def p (k : ℕ) (c : ℕ → ℂ) (n : ℕ) : ℂ := if n ≤ k then conv (q k c) c n else 0

def frame (k : ℕ) (c : ℕ → ℂ) : Mat 2 := !![p k c k, c 0; q k c k, 1]

def Mobius (k : ℕ) (c d : ℕ → ℂ) (T : Mat 2) : Prop :=
  ∀ n ≤ 2*k, T 0 0 * c n + (if n = 0 then T 0 1 else 0) = T 1 0 * conv c d n + T 1 1 * d n

variable {k : ℕ} {c d : ℕ → ℂ} {T : Mat 2}

@[simp] theorem conv_zero (u v : ℕ → ℂ) : conv u v 0 = u 0 * v 0 := by simp [conv]

@[simp] theorem q_zero (k : ℕ) (c : ℕ → ℂ) : q k c 0 = 1 := rfl

@[simp] theorem p_zero (k : ℕ) (c : ℕ → ℂ) : p k c 0 = c 0 := by simp [p]

theorem det_K (h : ∀ i, 0 < i → i < k → c i = 0) : (K k c).det = c k ^ k := by
  rw [Matrix.det_of_lowerTriangular]
  · simp [K]
  intro i j hij
  change i.val < j.val at hij
  apply h <;> have := j.isLt <;> omega

theorem det_frame (hk : 0 < k) (h : ∀ i, 0 < i → i < k → c i = 0) : (frame k c).det = c k := by
  have hp : p k c k = c k + q k c k * c 0 := by
    rw [p, if_pos le_rfl, conv, sum_range_succ, Nat.sub_self, sum_eq_single 0]
    · simp
    · intro i hi hn
      rw [mem_range] at hi
      rw [h (k-i) (by omega) (by omega), mul_zero]
    · exact fun hs => (hs (mem_range.mpr hk)).elim
  simp [frame, det_fin_two, hp, mul_comm]

variable {a b : ℕ → ℂ}

structure Fits (k : ℕ) (c a b : ℕ → ℂ) : Prop where
  top : ∀ n, k < n → a n = 0
  bottom : ∀ n, k < n → b n = 0
  eq : ∀ n ≤ 2*k, a n = conv b c n

private theorem row (hb : ∀ n, k < n → b n = 0) (i : Fin k) :
    conv b c (k+i.val+1) =
      (K k c *ᵥ (fun j => b (j.val+1))) i - b 0 * rhs k c i := by
  rw [conv, sum_range_succ', Nat.sub_zero, rhs, mul_neg, sub_neg_eq_add]
  congr 1
  let f := fun j => b (j+1) * c (k+i.val+1-(j+1))
  have hs : ∑ j ∈ range k, f j = ∑ j ∈ range (k+i.val+1), f j := by
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    simp only [mem_range] at hj
    exact mul_eq_zero_of_left (hb (j+1) (by omega)) _
  change ∑ j ∈ range (k+i.val+1), f j = _
  rw [← hs, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  simp [f, K, mul_comm]

private theorem extend_tail (z : ℂ) (v : Vec k) (n : ℕ) (h : k < n) : extend z v n = 0 := by
  cases n with
  | zero => omega
  | succ i => simp [extend, show ¬ i < k by omega]

private theorem fits_of_rows (z : ℂ) (v : Vec k) (h : K k c *ᵥ v = z • rhs k c) :
    Fits k c (fun n => if n ≤ k then conv (extend z v) c n else 0) (extend z v) := by
  refine ⟨fun n hn => if_neg hn.not_ge, extend_tail z v, ?_⟩
  intro n hn
  by_cases he : n ≤ k
  · exact if_pos he
  rw [if_neg he]
  let i : Fin k := ⟨n-k-1, by omega⟩
  have en : n = k+i.val+1 := by dsimp [i]; omega
  have ev : (fun j : Fin k => extend z v (j.val+1)) = v := by ext j; simp [extend]
  rw [en, row (extend_tail z v), ev, h]
  simp [extend]

theorem fits (hc : (K k c).det ≠ 0) : Fits k c (p k c) (q k c) := by
  apply fits_of_rows 1 (solution k c)
  rw [one_smul, solution, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hc), one_mulVec]

theorem Fits.unique (h : Fits k c a b) (hc : (K k c).det ≠ 0) (n : ℕ) :
    a n = b 0 * p k c n ∧ b n = b 0 * q k c n := by
  have hs : K k c *ᵥ (fun j => b (j.val+1)) = b 0 • rhs k c := by
    ext i
    have he := h.eq (k+i.val+1) (by have := i.isLt; omega)
    rw [h.top _ (by omega), row h.bottom] at he
    exact sub_eq_zero.mp he.symm
  have hv := congrArg (K k c)⁻¹.mulVec hs
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hc), one_mulVec, mulVec_smul] at hv
  have hh (m : ℕ) : b m = b 0 * q k c m := by
    cases m with
    | zero => simp
    | succ j =>
      by_cases hj : j < k
      · simpa [q, extend, hj, solution] using congrFun hv ⟨j, hj⟩
      · rw [h.bottom _ (by omega), (fits hc).bottom _ (by omega), mul_zero]
  refine ⟨?_, hh n⟩
  by_cases hn : n ≤ k
  · rw [h.eq n (by omega), p, if_pos hn, conv, conv, mul_sum]
    exact sum_congr rfl fun j _ => by rw [hh j, mul_assoc]
  rw [h.top _ (by omega), (fits hc).top _ (by omega), mul_zero]

open PowerSeries

private theorem product (a b : ℕ → ℂ) (n : ℕ) :
    coeff n (PowerSeries.mk a * PowerSeries.mk b) = conv a b n := by
  simp only [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_mk, conv]

private theorem fit_iff :
    (∀ n ≤ 2*k, a n = conv b c n) ↔ X^(2*k+1) ∣ PowerSeries.mk a - PowerSeries.mk b * PowerSeries.mk c := by
  simp only [X_pow_dvd_iff, Nat.lt_succ_iff, map_sub, coeff_mk, product, sub_eq_zero]

private def mix (T : Mat 2) (a b : ℕ → ℂ) (i : Fin 2) (n : ℕ) := T i 0 * a n + T i 1 * b n

private theorem mk_mix (i : Fin 2) :
    PowerSeries.mk (mix T a b i) = C (T i 0) * PowerSeries.mk a + C (T i 1) * PowerSeries.mk b := by
  ext n
  simp only [mix, coeff_mk, map_add, coeff_C_mul]

/-- Multiplication by the projective change of basis preserves the
Padé relation modulo the next power of X. -/
private theorem Mobius.transfer (h : Mobius k c d T) (hp : Fits k c a b) :
    Fits k d (mix T a b 0) (mix T a b 1) := by
  have ht (i : Fin 2) (n : ℕ) (hn : k < n) : mix T a b i n = 0 := by
    simp [mix, hp.top n hn, hp.bottom n hn]
  refine ⟨ht 0, ht 1, fit_iff.mpr ?_⟩
  let e := C (T 0 0) * PowerSeries.mk c + C (T 0 1) - (C (T 1 0) * (PowerSeries.mk c * PowerSeries.mk d) + C (T 1 1) * PowerSeries.mk d)
  have he : X^(2*k+1) ∣ e := by
    rw [X_pow_dvd_iff]
    intro n hn
    simpa only [e, map_sub, map_add, coeff_C_mul, product, coeff_mk, coeff_C, sub_eq_zero] using h n (by omega)
  have hu : PowerSeries.mk (mix T a b 0) - PowerSeries.mk (mix T a b 1) * PowerSeries.mk d =
      (C (T 0 0) - C (T 1 0) * PowerSeries.mk d) * (PowerSeries.mk a - PowerSeries.mk b * PowerSeries.mk c) + PowerSeries.mk b * e := by
    rw [mk_mix, mk_mix]
    unfold e
    ring
  rw [hu]
  exact dvd_add (dvd_mul_of_dvd_right (fit_iff.mp hp.eq) _) (dvd_mul_of_dvd_right he _)

private theorem Mobius.reverse (h : Mobius k c d T) :
    Mobius k d c !![T 1 1, -T 0 1; -T 1 0, T 0 0] := by
  intro n hn
  have hm := h n hn
  have he : conv d c n = conv c d n := by rw [← product, ← product, mul_comm]
  change T 1 1 * d n + (if n = 0 then -T 0 1 else 0) = -T 1 0 * conv d c n + T 0 0 * c n
  rw [he]
  split_ifs at hm ⊢ <;> linear_combination -hm

theorem Mobius.ordinary (h : Mobius k c d T) (hc : (K k c).det ≠ 0) (hT : T.det ≠ 0) :
    (K k d).det ≠ 0 := by
  intro hd
  obtain ⟨v, hv, he⟩ := exists_mulVec_eq_zero_iff.mpr hd
  let b := extend 0 v
  let a := fun n => if n ≤ k then conv b d n else 0
  have hp : Fits k d a b := fits_of_rows 0 v (by simpa only [zero_smul] using he)
  let U := !![T 1 1, -T 0 1; -T 1 0, T 0 0]
  have ht : Fits k c (mix U a b 0) (mix U a b 1) := h.reverse.transfer hp
  have hz : mix U a b 1 0 = 0 := by simp [mix, a, b, extend]
  apply hv
  ext i
  obtain ⟨h₁, h₂⟩ := ht.unique hc (i.val+1)
  rw [hz, zero_mul] at h₁ h₂
  have hb : b (i.val+1) = v i := by simp [b, extend]
  change T 1 1 * a (i.val+1) + -T 0 1 * b (i.val+1) = 0 at h₁
  change -T 1 0 * a (i.val+1) + T 0 0 * b (i.val+1) = 0 at h₂
  have hd' : T.det * b (i.val+1) = 0 := by
    rw [det_fin_two]
    linear_combination T 1 0 * h₁ + T 1 1 * h₂
  exact hb ▸ (mul_eq_zero.mp hd').resolve_left hT

theorem Mobius.frame_eq (h : Mobius k c d T) (hc : (K k c).det ≠ 0)
    (hd : (K k d).det ≠ 0) (hz : T 1 0 * c 0 + T 1 1 ≠ 0) :
    frame k d = (T 1 0 * c 0 + T 1 1)⁻¹ • (T * frame k c) := by
  have hu := (h.transfer (fits hc)).unique hd
  have h₁ := hu k
  have h₀ := hu 0
  simp only [mix, p_zero, q_zero, mul_one] at h₁ h₀
  have he : T * frame k c = (T 1 0 * c 0 + T 1 1) • frame k d := by
    ext i j
    rw [mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · exact h₁.1
    · simpa [frame] using h₀.1
    · exact h₁.2
    · simp [frame]
  rw [he, inv_smul_smul₀ hz]

theorem Mobius.denominator_ne_zero (h : Mobius k c d T) (hT : T.det ≠ 0) :
    T 1 0 * c 0 + T 1 1 ≠ 0 := by
  intro hz
  have he := h 0 (Nat.zero_le _)
  simp only [if_true, conv_zero] at he
  apply hT
  rw [det_fin_two]
  linear_combination (T 0 0 - T 1 0 * d 0) * hz - T 1 0 * he

theorem Mobius.nonsingular (h : Mobius k c d T) (hc : (K k c).det ≠ 0) (hT : T.det ≠ 0)
    (hf : (frame k c).det ≠ 0) : (frame k d).det ≠ 0 := by
  have hz := h.denominator_ne_zero hT
  rw [h.frame_eq hc (h.ordinary hc hT) hz, det_smul, det_mul]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hz)) (mul_ne_zero hT hf)

end
end ZilberPink.Coordinates.FlagJets.Recenter.Pade

/-!
## Differentiating directional Taylor coefficients

The first derivative with respect to the center of a directional
coefficient of order n is a mixed derivative of order n+1. It can
be recovered by varying the direction in an ordinary polynomial.
Field automorphisms act on that polynomial coefficient by coefficient.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter

open Function Filter Set
open scoped Topology
noncomputable section
variable {d : ℕ} {y : Vec d} {f g : Vec d → ℂ} (v : Vec d)

def coeff (f : Vec d → ℂ) (n : ℕ) (y : Vec d) : ℂ :=
  iteratedDeriv n (fun t : ℂ => f (y + t • v)) 0 / (n.factorial : ℂ)

private theorem diagonal (hf : AnalyticAt ℂ f y) (n : ℕ) :
    iteratedDeriv n (fun t : ℂ => f (y + t • v)) 0 = iteratedFDeriv ℂ n f y (fun _ => v) := by
  obtain ⟨p, hp⟩ : AnalyticAt ℂ (fun z => f (y + z)) 0 :=
    hf.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero _)
  refine (Jets.line_derivative hp n v).trans ?_
  obtain ⟨_, hh⟩ := hp
  simpa only [iteratedFDeriv_comp_add_left, add_zero, nsmul_eq_mul] using hh.factorial_smul v n

private theorem analytic_iterated (hf : AnalyticAt ℂ f y) (n : ℕ) :
    AnalyticAt ℂ (iteratedFDeriv ℂ n f) y := by
  have ha : AnalyticOnNhd ℂ f {y} := by rintro _ rfl; exact hf
  exact ha.iteratedFDeriv n y rfl

private theorem coeff_near (hf : AnalyticAt ℂ f y) (n : ℕ) :
    coeff v f n =ᶠ[𝓝 y] fun z => iteratedFDeriv ℂ n f z (fun _ => v) / (n.factorial : ℂ) :=
  hf.eventually_analyticAt.mono fun _ h => congrArg (· / (n.factorial : ℂ)) (diagonal v h n)

theorem coeff_analytic (hf : AnalyticAt ℂ f y) (n : ℕ) : AnalyticAt ℂ (coeff v f n) y := by
  let L := ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => Vec d) ℂ (fun _ => v)
  exact (((L.analyticAt _).comp (analytic_iterated hf n)).div_const).congr (coeff_near v hf n).symm

private theorem coeff_derivative (hf : AnalyticAt ℂ f y) (n : ℕ) (u : Vec d) :
    fderiv ℂ (coeff v f n) y u =
      iteratedFDeriv ℂ (n+1) f y (Fin.cons u (fun _ => v)) / (n.factorial : ℂ) := by
  have h := (analytic_iterated hf n).differentiableAt.hasFDerivAt.continuousMultilinear_apply_const
    (fun _ => v)
  rw [(coeff_near v hf n).fderiv_eq, iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons]
  simp only [div_eq_mul_inv]
  rw [(h.mul_const _).fderiv]
  exact mul_comm _ _

/-- The polynomial in t evaluating the diagonal derivative on v + t u
has linear term equal to the sum over n+1 identical mixed terms. -/
private theorem mixed (hf : AnalyticAt ℂ f 0) (n : ℕ) (u : Vec d) :
    ∃ P : Polynomial ℂ, (∀ t : ℂ, P.eval t = iteratedDeriv (n+1) (fun z : ℂ => f (z • (v + t • u))) 0) ∧
      P.derivative.eval 0 = (n+1 : ℕ) * iteratedFDeriv ℂ (n+1) f 0 (Fin.cons u (fun _ => v)) := by
  let D := iteratedFDeriv ℂ (n+1) f 0
  let W := fun t : ℂ => fun _ : Fin (n+1) => v + t • u
  let V := fun _ : Fin (n+1) => v
  let U := fun _ : Fin (n+1) => u
  have h₀ : W 0 = V := by simp [W, V]
  obtain ⟨q, _, hq⟩ := Jets.bounded_diagonal (n+1) D
  let P := PunctureChain.cut v (v+u) q
  have hP : (fun t => P.eval t) = D ∘ W := by
    funext t
    simp only [P, PunctureChain.eval_cut, PunctureChain.secant, add_sub_cancel_left, comp_apply, W, hq]
  refine ⟨P, fun t => (congrFun hP t).trans ?_, ?_⟩
  · simpa only [zero_add] using (diagonal (v + t • u) hf (n+1)).symm
  have hw : HasDerivAt W U 0 := by
    change HasDerivAt (fun t : ℂ => V + t • U) U 0
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const U).const_add V
  have hd := (D.hasFDerivAt (W 0)).comp_hasDerivAt 0 hw
  rw [← hP, h₀, ContinuousMultilinearMap.linearDeriv_apply] at hd
  rw [(P.hasDerivAt 0).unique hd]
  have hswap (i : Fin (n+1)) : D (update V i (U i)) = D (Fin.cons u (fun _ => v)) := by
    have he : update V i (U i) = Fin.cons u (fun _ => v) ∘ Equiv.swap 0 i := by
      funext j
      by_cases hj : j = i
      · subst j; simp [U]
      have he' : Equiv.swap 0 i j ≠ 0 := by
        simpa only [Equiv.swap_apply_right] using (Equiv.swap 0 i).injective.ne hj
      obtain ⟨k, hk⟩ := Fin.eq_succ_of_ne_zero he'
      simp [V, hj, hk]
    rw [he]
    exact hf.contDiffAt.iteratedFDeriv_comp_perm _ _
  simp only [hswap, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, D]

theorem coeff_fderiv_map {σ : ℂ ≃+* ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (h : ∀ (v : Vec d) (k : ℕ), σ (iteratedDeriv k (fun t : ℂ => f (t • v)) 0) =
      iteratedDeriv k (fun t : ℂ => g (t • (σ ∘ v))) 0) (n : ℕ) (u : Vec d) :
    σ (fderiv ℂ (coeff v f n) 0 u) = fderiv ℂ (coeff (σ ∘ v) g n) 0 (σ ∘ u) := by
  obtain ⟨P, hp, hd⟩ := mixed v hf n u
  obtain ⟨Q, hq, he⟩ := mixed (σ ∘ v) hg n (σ ∘ u)
  have hm : P.map σ.toRingHom = Q := by
    apply Polynomial.funext
    intro z
    obtain ⟨t, rfl⟩ := σ.surjective z
    have hv : σ ∘ (v + t • u) = (σ ∘ v) + σ t • (σ ∘ u) := by ext; simp
    rw [Polynomial.eval_map]
    change Polynomial.eval₂ σ.toRingHom (σ.toRingHom t) P = _
    rw [Polynomial.eval₂_at_apply, hp, hq, ← hv]
    exact h _ _
  rw [← hm, Polynomial.derivative_map, Polynomial.eval_map, ← map_zero σ.toRingHom,
    Polynomial.eval₂_at_apply, hd, map_mul, map_natCast] at he
  have ht := mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) he
  rw [coeff_derivative v hf, coeff_derivative _ hg, map_div₀, map_natCast]
  exact congrArg (· / (n.factorial : ℂ)) ht

/-- A nonconstant analytic germ has nonzero positive-order Taylor
coefficient along an integral direction. -/
theorem exists_coeff_ne_zero (hf : AnalyticAt ℂ f 0) (hn : ¬ ∀ᶠ y in 𝓝 0, f y = f 0) :
    ∃ (v : Fin d → ℤ) (n : ℕ), 0 < n ∧ coeff (fun i => (v i : ℂ)) f n 0 ≠ 0 := by
  by_contra! h
  have hz (n : ℕ) (hn' : 0 < n) (v : Vec d) : iteratedDeriv n (fun t : ℂ => f (t • v)) 0 = 0 := by
    obtain ⟨q, _, hq⟩ := Jets.bounded_diagonal n (iteratedFDeriv ℂ n f 0)
    have he (u : Vec d) : iteratedDeriv n (fun t : ℂ => f (t • u)) 0 = MvPolynomial.eval u q := by
      simpa only [zero_add] using (diagonal u hf n).trans (hq u)
    have hq' : q = 0 := by
      apply MvPolynomial.funext_set (fun _ => Set.range (fun z : ℤ => (z : ℂ)))
        (fun _ => Set.infinite_range_of_injective Int.cast_injective)
      intro w hw
      choose a ha using fun i => hw i (mem_univ _)
      have hh := h a n hn'
      rw [coeff, funext ha, div_eq_zero_iff] at hh
      have ht := hh.resolve_right (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
      simpa only [zero_add, he, map_zero] using ht
    rw [he, hq', map_zero]
  apply hn
  have ha : AnalyticAt ℂ (fun y => f y - f 0) 0 := hf.sub analyticAt_const
  have hh := OrbitDescent.Jet.germ_of_directions ha (fun v _ => by
    apply Fuchsian.FilteredLine.DifferentialTests.germ_zero (OrbitDescent.Jet.along_analytic ha v)
    intro k
    rcases k with _ | k
    · simp
    rw [iteratedDeriv_fun_sub (OrbitDescent.Jet.along_analytic hf v).contDiffAt contDiffAt_const,
      hz _ (Nat.succ_pos _) v, iteratedDeriv_const]
    simp)
  exact hh.mono fun _ he => sub_eq_zero.mp he

end
end ZilberPink.Coordinates.FlagJets.Recenter
