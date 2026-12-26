import ZilberPink.ACYTaylor
import ZilberPink.ArithmeticTransport.Discriminants
import ZilberPink.CharacterFamily
import ZilberPink.RiemannCoverRadius
import ZilberPink.RiemannMomentPresentation

/-!
# A tuple separating sheets also in the limit

Along a subsequence one coordinate suffices at each limiting nonpuncture.
The coordinate and the discriminant lower bound may depend on that point.
-/

/-!
## Compactness of polynomials of uniformly bounded growth

Finite exceptional sets may vary. The Cauchy estimate on the unit
circle bounds all coefficients; growth at infinity bounds the degree
-/

namespace ZilberPink.RiemannCover.Moments
open Set Function Filter PathCover
open scoped Topology
open private derivatives_eval from ZilberPink.ACYTaylor
open private iteratedDeriv_eq_zero_of_growth from ZilberPink.PolynomialExtension
noncomputable section

private theorem deriv_coeff (p : Polynomial ℂ) (j : ℕ) :
    iteratedDeriv j (fun t => p.eval t) 0 = (j.factorial : ℂ) * p.coeff j := by
  simp only [derivatives_eval,←Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative,
    zero_add, Nat.descFactorial_self, nsmul_eq_mul]

theorem growth_coeff {P : Finset ℂ} {N : ℕ} {C : ℝ} {p : Polynomial ℂ}
    (h : ∀ z ∉ P, ‖p.eval z‖ ≤ C * (1+‖z‖)^N) :
    p.natDegree ≤ N ∧ ∀ j, ‖p.coeff j‖ ≤ C * 2^N := by
  have hg (z : ℂ) : ‖p.eval z‖ ≤ C * (1+‖z‖)^N :=
    closure_minimal (s := punctured P) h
      (isClosed_le p.continuous.norm (continuous_const.mul ((continuous_const.add continuous_norm).pow N)))
      (P.finite_toSet.countable.dense_compl ℂ z)
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hg 0)
  constructor
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    have hh (z : ℂ) (hz : 1 ≤ ‖z‖) : ‖p.eval z‖ ≤ (C*2^N) * ‖z‖^N := by
      rw [mul_assoc,←mul_pow]
      exact (hg z).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hC)
    have ht := iteratedDeriv_eq_zero_of_growth p.differentiable hj hh
    rw [deriv_coeff] at ht
    exact (mul_eq_zero.mp ht).resolve_left (Nat.cast_ne_zero.mpr j.factorial_ne_zero)
  intro j
  have he : ‖iteratedDeriv j (fun t => p.eval t) 0‖ ≤ j.factorial * (C*2^N) / 1^j := by
    refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j (by norm_num) p.differentiable.diffContOnCl ?_
    intro z hz
    simpa only [mem_sphere_zero_iff_norm.mp hz, one_add_one_eq_two] using hg z
  rw [deriv_coeff, norm_mul, Complex.norm_natCast, one_pow, div_one] at he
  exact le_of_mul_le_mul_left he (by positivity)

theorem bounded_subseq {ι : Type} [Fintype ι] (u : ℕ → ι → ℂ) {C : ℝ}
    (h : ∀ k i, ‖u k i‖ ≤ C) :
    ∃ (v : ι → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 v) := by
  have hc : IsCompact (univ.pi (fun _ : ι => Metric.closedBall (0 : ℂ) C)) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨v, _, φ, hφ, hv⟩ := hc.tendsto_subseq (x := u) fun k i _ => mem_closedBall_zero_iff.mpr (h k i)
  exact ⟨v, φ, hφ, hv⟩

theorem polynomial_subseq {P : ℕ → Finset ℂ} {N : ℕ} {C : ℝ} (p : ℕ → Polynomial ℂ)
    (h : ∀ k z, z ∉ P k → ‖(p k).eval z‖ ≤ C * (1+‖z‖)^N) :
    ∃ (q : Polynomial ℂ) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ z : ℂ, Tendsto (fun k => (p (φ k)).eval z) atTop (𝓝 (q.eval z)) := by
  have hb k := growth_coeff (h k)
  let a (k : ℕ) (i : Fin (N+1)) := (p k).coeff i.val
  obtain ⟨v, φ, hφ, hv⟩ := bounded_subseq a fun k i => (hb k).2 i.val
  refine ⟨∑ i : Fin (N+1), Polynomial.monomial i.val (v i), φ, hφ, fun z => ?_⟩
  have he k : (p k).eval z = ∑ i : Fin (N+1), a k i * z^i.val := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hb k).1),←Fin.sum_univ_eq_sum_range]
  simp only [he, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  exact tendsto_finsetSum _ fun i _ => (tendsto_pi_nhds.mp hv i).mul_const _

end
end ZilberPink.RiemannCover.Moments

/-!
## Simultaneous separation on moving finite covers

A first coordinate has a nonzero limiting discriminant. Use a separate coordinate
at each remaining limiting collision and one more for collisions in individual covers
-/

namespace ZilberPink.RiemannCover.Sheets
open Function Set Filter Energy PathCover
open scoped Topology
noncomputable section

variable {P : ℕ → Finset ℂ} {P₀ : Finset ℂ} {Ω : ℕ → Type}
variable [∀ k, TopologicalSpace (Ω k)] [∀ k, T2Space (Ω k)] {π : ∀ k, Ω k → punctured (P k)}
variable (S : ∀ k, Sheets (π k)) {q d : ℕ} {R : ℝ}

private theorem first_discr (hd : ∀ k, (S k).degree ≤ d) (hq : ∀ k, (P k).card ≤ q)
    (hR : ∀ k, RiemannCover.size (P k) ≤ R)
    (hp : ∀ z ∉ P₀, ∃ r>0, ∀ᶠ k in atTop, r ≤ radius (P k) z) :
    ∃ (C : ℝ) (f : ∀ k, Ω k → ℂ) (φ : ℕ → ℕ) (p : Polynomial ℂ),
      StrictMono φ ∧ p ≠ 0 ∧ 1 ≤ C ∧ (∀ k, (S k).Controlled (f k)) ∧
      (∀ k y, ‖f k y‖ ≤ C*(1+‖(π k y).val‖)^(2+q*2)) ∧
      (∀ k, ∃ t, Injective (f k ∘ (S k).list t)) ∧
      ∀ z ∉ P₀, p.eval z ≠ 0 → ∃ δ > (0 : ℝ), ∀ᶠ k in atTop,
        ∃ (t : punctured (P (φ k))), t.val = z ∧ δ ≤ ‖discr (f (φ k) ∘ (S (φ k)).list t)‖ := by
  obtain ⟨a, ha⟩ := P₀.finite_toSet.exists_notMem
  obtain ⟨C, f, hC, hf, hb, hi, he⟩ := sequence_separator S hd hq hR a (hp a ha)
  choose D hD hB using fun k => (S k).discr_polynomial (hf k) hC (hb k)
  have h (k : ℕ) (z : ℂ) (_ : z ∉ P k) : ‖(D k).eval z‖ ≤ (2*C)^(d*d)*(1+‖z‖)^((2+q*2)*(d*d)) := by
    have hk := Nat.mul_le_mul (hd k) (hd k)
    exact (hB k z).trans (mul_le_mul (pow_le_pow_right₀ (by linarith) hk)
      (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg z)) (Nat.mul_le_mul_left _ hk))
      (by positivity) (by positivity))
  obtain ⟨p, φ, hφ, hl⟩ := Moments.polynomial_subseq D h
  have hh : 1 ≤ ‖p.eval a‖ := by
    refine ge_of_tendsto (hl a).norm ((hφ.tendsto_atTop.eventually he).mono fun k hk => ?_)
    obtain ⟨t, ht, hu⟩ := hk
    rwa [←ht, hD]
  have hn : p ≠ 0 := fun h => by norm_num [h] at hh
  refine ⟨C, f, φ, p, hφ, hn, hC, hf, hb, hi, fun z hz hv => ?_⟩
  obtain ⟨r, hr, ht⟩ := hp z hz
  have hu := norm_pos_iff.mpr hv
  refine ⟨‖p.eval z‖/2, by positivity, ?_⟩
  filter_upwards [hφ.tendsto_atTop.eventually ht,(hl z).norm.eventually (lt_mem_nhds (half_lt_self hu))] with k h₁ h₂
  let t : punctured (P (φ k)) := ⟨z, mem_of_radius (hr.trans_le h₁)⟩
  exact ⟨t, rfl, h₂.le.trans_eq (congrArg norm (hD _ t))⟩

theorem separating_tuple (hd : ∀ k, (S k).degree ≤ d) (hq : ∀ k, (P k).card ≤ q)
    (hR : ∀ k, RiemannCover.size (P k) ≤ R)
    (hp : ∀ z ∉ P₀, ∃ r>0, ∀ᶠ k in atTop, r ≤ radius (P k) z) :
    ∃ (φ : ℕ → ℕ) (n : ℕ) (B : ℝ) (F : ∀ k, (S k).CoordinatesOn n),
      StrictMono φ ∧ 1 ≤ B ∧ (∀ k i y, ‖(F k).v y i‖ ≤ B * (1+‖(π k y).val‖)^(2+q*2)) ∧
      (∀ k t, ∃ i, Injective (fun b => (F k).v ((S k).list t b) i)) ∧
      ∀ z ∉ P₀, ∃ (i : Fin n) (δ : ℝ), 0 < δ ∧ ∀ᶠ k in atTop,
        ∃ t : punctured (P (φ k)), t.val = z ∧
          δ ≤ ‖discr (fun b => (F (φ k)).v ((S (φ k)).list t b) i)‖ := by
  classical
  obtain ⟨C, f, φ, p, hφ, hn, hC, hf, hb, hi, he⟩ := first_discr S hd hq hR hp
  have hbad (k : ℕ) : {t | ¬ Injective (f k ∘ (S k).list t)}.Finite := by
    obtain ⟨t, ht⟩ := hi k
    exact (S k).bad_finite (hf k) t ht
  choose g hg hb' hi' using fun k => (S k).separates_bounded q (hq k) (hbad k).toFinset
  let A := p.roots.toFinset \ P₀
  choose C' v hC' hv hB' _ hi'' using fun z : ↥A =>
    sequence_separator S hd hq hR z.val (hp z.val (Finset.mem_sdiff.mp z.property).2)
  let J := Bool ⊕ ↥A
  let u : J → ∀ k, Ω k → ℂ := Sum.elim (fun b => if b then f else g) v
  let M : J → ℝ := Sum.elim (fun b => if b then C else 1) C'
  obtain ⟨B, hB⟩ := (finite_range M).bddAbove
  have hs (i : J) (k : ℕ) : (S k).Controlled (u i k) ∧
      ∀ y, ‖u i k y‖ ≤ M i * (1+‖(π k y).val‖)^(2+q*2) := by
    rcases i with (_ | _) | z
    · exact ⟨hg k, fun y => (hb' k y).trans_eq (one_mul _).symm⟩
    · exact ⟨hf k, hb k⟩
    exact ⟨hv z k, hB' z k⟩
  let e := Fintype.equivFin J
  let w := fun k y i => u (e.symm i) k y
  have hw k (i : J) (y : Ω k) : w k y (e i) = u i k y := by simp [w]
  have hi₁ (k : ℕ) (t : punctured (P k)) : ∃ i, Injective (fun b => w k ((S k).list t b) i) := by
    by_cases h : Injective (f k ∘ (S k).list t)
    · refine ⟨e (.inl true), ?_⟩
      simp only [hw]
      exact h
    refine ⟨e (.inl false), ?_⟩
    simp only [hw]
    exact hi' k t ((hbad k).mem_toFinset.mpr h)
  let F (k : ℕ) : (S k).CoordinatesOn (Fintype.card J) := ⟨w k, fun i => (hs _ k).1, by
    intro x y h h'
    obtain ⟨i, hi⟩ := hi₁ k (π k x)
    obtain ⟨a, ha⟩ := (S k).list_surj (rfl : π k x = π k x)
    obtain ⟨b, hb⟩ := (S k).list_surj h.symm
    have : a = b := hi (by simpa only [ha, hb] using congrFun h' i)
    exact ha.symm.trans (this ▸ hb)⟩
  refine ⟨φ, _, B, F, hφ, hB (mem_range_self (.inl false : J)), fun k i y => ?_, hi₁, fun z hz => ?_⟩
  · exact ((hs (e.symm i) k).2 y).trans (mul_le_mul_of_nonneg_right (hB (mem_range_self _)) (by positivity))
  have hh k (i : J) (t : punctured (P k)) :
      (fun b => (F k).v ((S k).list t b) (e i)) = u i k ∘ (S k).list t := funext fun b => hw _ i _
  by_cases h : p.eval z = 0
  · let j : ↥A := ⟨z, Finset.mem_sdiff.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr h), hz⟩⟩
    refine ⟨e (.inr j), 1, zero_lt_one, ?_⟩
    simp only [hh]
    exact hφ.tendsto_atTop.eventually (hi'' j)
  obtain ⟨δ, hδ, hδ'⟩ := he z hz h
  refine ⟨e (.inl true), δ, hδ, ?_⟩
  simp only [hh]
  exact hδ'

end
end ZilberPink.RiemannCover.Sheets

/-!
## Size and admissible radii depend continuously on a family of punctures
-/

namespace ZilberPink.Energy.Characters.Family
open Set Function Filter RiemannCover
open scoped Topology
noncomputable section
variable {B : Type*} [TopologicalSpace B] {q : ℕ} (D : Family B q)

private theorem branch_inj (x : B) : ∀ᶠ y in 𝓝 x, Injective (D.branch x y) := by
  have h := continuousAt_pi.mp (D.local_branch x).self_of_nhds.1
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hn : i = j
  · exact .of_forall fun _ _ => hn
  have he : (D.branch x x i - D.branch x x j) ≠ 0 := by
    rw [D.center]
    exact sub_ne_zero.mpr ((D.sites x).injective.ne hn)
  exact ((h i).sub (h j) |>.eventually_ne he).mono fun _ h' e => (h' (sub_eq_zero.mpr e)).elim

private theorem branch_sum (x : B) (z : ℂ) :
    ∀ᶠ y in 𝓝 x, (D.X y).P.card = q ∧
      size (D.X y).P = 1 + ∑ i, ‖D.branch x y i‖ ∧ zeros (D.X y).P z = ∏ i, (z-D.branch x y i) := by
  filter_upwards [D.branch_inj x, D.local_branch x] with y hi hy
  have he : (D.X y).P = Finset.univ.image (D.branch x y) := by
    apply Finset.coe_injective
    rw [Finset.coe_image, Finset.coe_univ, image_univ, hy.2]
  rw [he, RiemannCover.size, zeros, Finset.card_image_of_injective _ hi, Finset.sum_image hi.injOn,
    Finset.prod_image hi.injOn, Finset.card_fin]
  exact ⟨rfl, rfl, rfl⟩

theorem continuous_size : Continuous (fun x => size (D.X x).P) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have h := continuousAt_pi.mp (D.local_branch x).self_of_nhds.1
  have hc : ContinuousAt (fun y => 1 + ∑ i, ‖D.branch x y i‖) x :=
    continuousAt_const.add (tendsto_finsetSum _ fun i _ => (h i).norm)
  exact hc.congr_of_eventuallyEq ((D.branch_sum x 0).mono fun _ he => he.2.1)

theorem continuous_radius (z : ℂ) : Continuous (fun x => radius (D.X x).P z) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have h := continuousAt_pi.mp (D.local_branch x).self_of_nhds.1
  have hc : ContinuousAt (fun y => ∏ i, (z - D.branch x y i)) x :=
    tendsto_finsetProd _ fun i _ => continuousAt_const.sub (h i)
  have hp := one_le_size (D.X x).P
  have hh : ContinuousAt (fun y => ‖∏ i, (z - D.branch x y i)‖ /
      (4 * (size (D.X y).P * (1 + ‖z‖))^q)) x :=
    hc.norm.div (continuousAt_const.mul ((D.continuous_size.continuousAt.mul continuousAt_const).pow q))
      (by positivity)
  apply hh.congr_of_eventuallyEq
  filter_upwards [D.branch_sum x z] with y hy
  rw [radius, hy.1, hy.2.2]

theorem pole_limits {a : ℕ → B} {x : B} (ha : Tendsto a atTop (𝓝 x)) :
    (∀ k, (D.X (a k)).P.card ≤ q) ∧ (∃ R, ∀ k, size (D.X (a k)).P ≤ R) ∧
    (∀ z ∉ (D.X x).P, ∃ r>0, ∀ᶠ k in atTop, r ≤ radius (D.X (a k)).P z) := by
  obtain ⟨R, hR⟩ := ((D.continuous_size.tendsto x).comp ha).bddAbove_range
  refine ⟨fun k => (D.branch_sum (a k) 0).self_of_nhds.1.le,
    ⟨R, fun k => hR (mem_range_self k)⟩, fun z hz => ?_⟩
  have ht := radius_pos hz
  exact ⟨_, half_pos ht,(((D.continuous_radius z).tendsto x).comp ha).eventually
    (le_mem_nhds (half_lt_self ht))⟩

end
end ZilberPink.Energy.Characters.Family
