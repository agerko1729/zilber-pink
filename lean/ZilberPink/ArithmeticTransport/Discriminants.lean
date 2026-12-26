import Mathlib.Topology.Algebra.MvPolynomial
import ZilberPink.ArithmeticTransport.Interpolation
import ZilberPink.RiemannModelSeparate

/-!
# Simultaneous separation on nearby covers

Discriminants of separators with a common growth bound are polynomials
of bounded degree. One additional coordinate handles exceptional fibers.
-/

namespace ZilberPink.RiemannCover.Sheets
open Function Set Filter Energy PathCover
open scoped Topology
open private pairs eval_pairs pairs_nonzero perm_pairs from ZilberPink.RiemannModelDiscriminant
noncomputable section

variable {J L : Type} [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]

def discr (u : J → ℂ) := MvPolynomial.eval u pairs

theorem discr_ne (u : J → ℂ) : discr u ≠ 0 ↔ Injective u := pairs_nonzero u

theorem discr_continuous : Continuous (discr : (J → ℂ) → ℂ) :=
  MvPolynomial.continuous_eval _

private def gap (u : J → ℂ) (i j : J) : ℂ := if i = j then 1 else u i - u j

theorem discr_comp (u : J → ℂ) (e : L ≃ J) : discr (u ∘ e) = discr u := by
  unfold discr
  rw [eval_pairs, eval_pairs]
  change ∏ i, ∏ j, gap (u ∘ e) i j = ∏ i, ∏ j, gap u i j
  have he (i j : L) : gap (u ∘ e) i j = gap u (e i) (e j) := by simp [gap]
  simp_rw [he, Equiv.prod_comp e (gap u _)]
  exact Equiv.prod_comp e (fun i => ∏ j, gap u i j)

theorem discr_bound {u : J → ℂ} {B : ℝ} (hB : 1 ≤ B) (h : ∀ j, ‖u j‖ ≤ B) :
    ‖discr u‖ ≤ (2*B)^(Fintype.card J * Fintype.card J) := by
  rw [discr, eval_pairs, norm_prod, pow_mul,← Finset.card_univ,← Finset.prod_const]
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_prod,← Finset.prod_const]
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => ?_
  change ‖gap u i j‖ ≤ 2 * B
  unfold gap
  split_ifs
  · rw [norm_one]
    linarith
  linarith [norm_sub_le (u i) (u j), h i, h j]

variable {Ω : Type} [TopologicalSpace Ω] [T2Space Ω] {P : Finset ℂ} {π : Ω → punctured P}
variable (S : Sheets π) {f : Ω → ℂ}

theorem discr_polynomial {C : ℝ} {N : ℕ} (h : S.Controlled f) (hC : 1 ≤ C)
    (hf : ∀ y, ‖f y‖ ≤ C*(1+‖(π y).val‖)^N) :
    ∃ p : Polynomial ℂ, (∀ t, p.eval t.val = discr (f ∘ S.list t)) ∧
      ∀ z : ℂ, ‖p.eval z‖ ≤ (2*C)^(S.degree*S.degree)*(1+‖z‖)^(N*(S.degree*S.degree)) := by
  obtain ⟨p, hp⟩ := S.symmetric_polynomial h pairs perm_pairs
  refine ⟨p, hp, ?_⟩
  have hd : Dense (punctured P) := P.finite_toSet.countable.dense_compl ℂ
  intro z
  refine closure_minimal (s := punctured P) ?_
      (isClosed_le p.continuous.norm
        (continuous_const.mul ((continuous_const.add continuous_norm).pow _))) (hd z)
  intro w hw
  let t : punctured P := ⟨w, hw⟩
  have hB : 1 ≤ C*(1+‖w‖)^N := one_le_mul_of_one_le_of_one_le hC
    (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
  have hb (i : S.I) : ‖(f ∘ S.list t) i‖ ≤ C*(1+‖w‖)^N := by
    simpa only [comp_apply, S.list_proj] using hf (S.list t i)
  change ‖p.eval t.val‖ ≤ _
  rw [hp]
  simpa only [discr, I, Fintype.card_fin,← mul_assoc, mul_pow,← pow_mul] using discr_bound hB hb

theorem numbered_uniform (q d : ℕ) (R r : ℝ) (hR : 1 ≤ R) (hr : 0 < r) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {Ω : Type} [TopologicalSpace Ω] [T2Space Ω] {P : Finset ℂ}
      {π : Ω → punctured P} (S : Sheets π) (z : punctured P),
      S.degree ≤ d → P.card ≤ q → RiemannCover.size P ≤ R → ‖z.val‖ ≤ R → r ≤ radius P z.val →
      ∃ f, S.Controlled f ∧ (∀ y, ‖f y‖ ≤ B*(1+‖(π y).val‖)^(2+q*2)) ∧
        ∀ i, f (S.list z i) = (i.val : ℂ) := by
  obtain ⟨C, hC, h⟩ := separator_uniform q R r hR hr
  let B := max 1 ((d : ℝ)*d*C)
  refine ⟨B, le_max_left _ _, ?_⟩
  intro Ω _ _ P π S z hd hq hP hz ht
  choose g ha hb he ho using fun i => h S.cover (S.list z i) hq hP
    (by rw [S.list_proj]; exact hz) (by rw [S.list_proj]; exact ht)
  let f := fun y => ∑ i : S.I, (i.val : ℂ) * g i y
  have hbound (y) : ‖f y‖ ≤ B*(1+‖(π y).val‖)^(2+q*2) := by
    let A := (1+‖(π y).val‖)^(2+q*2)
    have hA : 0 ≤ A := by unfold A; positivity
    calc
      _ ≤ ∑ i : S.I, ‖(i.val : ℂ) * g i y‖ := norm_sum_le _ _
      _ ≤ ∑ _ : S.I, (d : ℝ) * (C*A) := Finset.sum_le_sum fun i _ => by
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul (Nat.cast_le.mpr (i.isLt.le.trans hd)) (hb i y) (norm_nonneg _) (by positivity)
      _ = S.degree * ((d : ℝ) * (C*A)) := by simp [I]
      _ ≤ (d : ℝ) * (d * (C*A)) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (by positivity)
      _ ≤ _ := by
        rw [←mul_assoc,←mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) hA
  refine ⟨f,⟨fun y => ?_, Grows.of_bound hbound⟩, hbound, fun i => ?_⟩
  · exact Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (ha j y)
  unfold f
  rw [Finset.sum_eq_single i, he, mul_one]
  · intro j _ hj
    rw [ho j _ ((S.list_proj z i).trans (S.list_proj z j).symm) ((S.list_inj z).ne hj.symm), mul_zero]
  simp

end
end ZilberPink.RiemannCover.Sheets

/-!
## One bounded coordinate can separate any finite collection of fibers
-/

namespace ZilberPink.RiemannCover.Sheets
open Function Set Filter Energy PathCover
open scoped Topology
noncomputable section
variable {J : Type} [Finite J]

private theorem injective_eventually {u v : J → ℂ} (h : Injective u ∨ Injective v) :
    ∀ᶠ c : ℂ in cofinite, Injective (fun i => u i + c * v i) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases he : i = j
  · exact .of_forall fun _ _ => he
  by_cases hn : v i = v j
  · have hu := h.resolve_right (fun hv => he (hv hn))
    refine .of_forall fun c hc => hu ?_
    simpa only [hn, add_left_inj] using hc
  filter_upwards [eventually_cofinite_ne ((u j - u i) / (v i - v j))] with c hc ha
  exact (hc ((eq_div_iff (sub_ne_zero.mpr hn)).mpr (by linear_combination ha))).elim

variable {Ω : Type} [TopologicalSpace Ω] [T2Space Ω] {P : Finset ℂ} {π : Ω → punctured P}
variable (S : Sheets π)

theorem separates_bounded (q : ℕ) (hP : P.card ≤ q) (U : Finset (punctured P)) :
    ∃ f, S.Controlled f ∧ (∀ y, ‖f y‖ ≤ (1+‖(π y).val‖)^(2+q*2)) ∧
      ∀ z ∈ U, Injective (f ∘ S.list z) := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0,⟨fun _ => analyticAt_const, Grows.const _ _⟩, fun _ => ?_, by simp⟩
    rw [norm_zero]; positivity
  | @insert z U _ ih =>
    obtain ⟨f, hf, hb, hi⟩ := ih
    obtain ⟨B, hB, H⟩ := numbered_uniform q S.degree (max (RiemannCover.size P) ‖z.val‖) (radius P z.val)
      ((one_le_size P).trans (le_max_left _ _)) (radius_pos z.property)
    obtain ⟨g, hg, hc, he⟩ := H S z le_rfl hP (le_max_left _ _) (le_max_right _ _) le_rfl
    have hj : Injective (g ∘ S.list z) := by
      intro i j e
      simp only [comp_apply, he, Nat.cast_inj] at e
      exact Fin.ext e
    have ha (w : ↥(insert z U)) : Injective (f ∘ S.list w.val) ∨ Injective (g ∘ S.list w.val) := by
      rcases Finset.mem_insert.mp w.property with h | h
      · rw [h]; exact .inr hj
      exact .inl (hi _ h)
    obtain ⟨a, ha⟩ := (eventually_all.mpr fun w => injective_eventually (ha w)).exists
    let r := 1 + ‖a‖ * B
    have hr : 0 < r := by unfold r; positivity
    let F := fun y => (f y + a * g y) / (r : ℂ)
    have hh (y : Ω) : ‖F y‖ ≤ (1+‖(π y).val‖)^(2+q*2) := by
      rw [show F y = _ from rfl, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_le_iff₀ hr]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      calc
        _ ≤ _ := add_le_add (hb y) (mul_le_mul_of_nonneg_left (hc y) (norm_nonneg a))
        _ = _ := by unfold r; ring
    have hl : Grows (fun y => (π y).val) F := Grows.of_bound (C := 1) (by simpa only [one_mul] using hh)
    refine ⟨F,⟨fun y => ((hf.analytic y).add (analyticAt_const.mul (hg.analytic y))).div_const, hl⟩, hh, ?_⟩
    intro w hw i j e
    exact ha ⟨w, hw⟩ ((div_left_inj' (Complex.ofReal_ne_zero.mpr hr.ne')).mp e)

end
end ZilberPink.RiemannCover.Sheets

namespace ZilberPink.RiemannCover.Sheets
open Function Set Filter Energy PathCover
open scoped Topology
open private pairs eval_pairs from ZilberPink.RiemannModelDiscriminant
noncomputable section

theorem numbered_discr {d : ℕ} {u : Fin d → ℂ} (h : ∀ i, u i = (i.val : ℂ)) :
    1 ≤ ‖discr u‖ := by
  rw [discr, eval_pairs, norm_prod]
  refine Finset.one_le_prod fun i _ => ?_
  rw [norm_prod]
  refine Finset.one_le_prod fun j _ => ?_
  change 1 ≤ ‖if i = j then 1 else u i - u j‖
  split_ifs with he
  · simp
  rw [h i, h j]
  rcases lt_or_gt_of_ne he with hij | hji
  · have hh : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
    linarith [norm_sub_norm_le (j.val : ℂ) (i.val : ℂ), Complex.norm_natCast i.val, Complex.norm_natCast j.val,
      norm_sub_rev (j.val : ℂ) (i.val : ℂ)]
  · have hh : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hji
    linarith [norm_sub_norm_le (i.val : ℂ) (j.val : ℂ), Complex.norm_natCast i.val, Complex.norm_natCast j.val]

theorem mem_of_radius {P : Finset ℂ} {z : ℂ} (hz : 0 < radius P z) : z ∉ P := by
  intro h
  have he : zeros P z = 0 := Finset.prod_eq_zero h (sub_self z)
  simp only [radius, he, norm_zero, zero_div, lt_self_iff_false] at hz

variable {P : ℕ → Finset ℂ} {Ω : ℕ → Type} [∀ k, TopologicalSpace (Ω k)] [∀ k, T2Space (Ω k)]
variable {π : ∀ k, Ω k → punctured (P k)} (S : ∀ k, Sheets (π k)) {q d : ℕ} {R : ℝ}

/-- A scalar coordinate with a common growth bound and uniform separation at
one specified limiting point. Even at exceptional indices it separates some fiber. -/
theorem sequence_separator (hd : ∀ k, (S k).degree ≤ d) (hq : ∀ k, (P k).card ≤ q)
    (hR : ∀ k, RiemannCover.size (P k) ≤ R) (z : ℂ) (hz : ∃ r>0, ∀ᶠ k in atTop, r ≤ radius (P k) z) :
    ∃ (C : ℝ) (f : ∀ k, Ω k → ℂ), 1 ≤ C ∧ (∀ k, (S k).Controlled (f k)) ∧
      (∀ k y, ‖f k y‖ ≤ C*(1+‖(π k y).val‖)^(2+q*2)) ∧
      (∀ k, ∃ t, Injective (f k ∘ (S k).list t)) ∧
      ∀ᶠ k in atTop, ∃ (t : punctured (P k)), t.val = z ∧ 1 ≤ ‖discr (f k ∘ (S k).list t)‖ := by
  obtain ⟨r, hr, hz⟩ := hz
  obtain ⟨C, hC, H⟩ := numbered_uniform q d (max R ‖z‖) r
    (((one_le_size (P 0)).trans (hR 0)).trans (le_max_left _ _)) hr
  have h (k : ℕ) : ∃ f : Ω k → ℂ, (S k).Controlled f ∧
      (∀ y, ‖f y‖ ≤ C*(1+‖(π k y).val‖)^(2+q*2)) ∧
      (∃ t, Injective (f ∘ (S k).list t)) ∧
      (r ≤ radius (P k) z → ∃ t, t.val = z ∧ 1 ≤ ‖discr (f ∘ (S k).list t)‖) := by
    by_cases hk : r ≤ radius (P k) z
    · let t : punctured (P k) := ⟨z, mem_of_radius (hr.trans_le hk)⟩
      obtain ⟨f, hf, hb, he⟩ := H (S k) t (hd k) (hq k) ((hR k).trans (le_max_left _ _))
        (le_max_right _ _) hk
      have hl : 1 ≤ ‖discr (f ∘ (S k).list t)‖ := numbered_discr he
      exact ⟨f, hf, hb,⟨t,(discr_ne _).mp (norm_pos_iff.mp (zero_lt_one.trans_le hl))⟩, fun _ => ⟨t, rfl, hl⟩⟩
    obtain ⟨w, hw⟩ := (P k).finite_toSet.exists_notMem
    let t : punctured (P k) := ⟨w, hw⟩
    obtain ⟨f, hf, hb, hi⟩ := (S k).separates_bounded q (hq k) {t}
    exact ⟨f, hf, fun y => (hb y).trans (le_mul_of_one_le_left (by positivity) hC),
      ⟨t, hi t (Finset.mem_singleton_self t)⟩, fun h => (hk h).elim⟩
  choose f hf hb hi he using h
  exact ⟨C, f, hC, hf, hb, hi, hz.mono he⟩

end
end ZilberPink.RiemannCover.Sheets
