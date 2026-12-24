import ZilberPink.CompactCounts.Parametrization
import ZilberPink.LineApproxBoxes
import ZilberPink.PeriodBounds.Counting
import ZilberPink.WeierstrassDivision

/-!
# Uniform Taylor approximation in the free variables

A rectangular truncation uses at most `k^d` terms. The center and
auxiliary parameters are allowed to move near zero.
-/

namespace ZilberPink.Coordinates.HorizontalDimension

open Filter Set Module
open scoped Topology
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

private theorem truncate_one (k : ℕ) {f : E × ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ R : E → Vec k, AnalyticAt ℂ R 0 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ y in 𝓝 0, ‖f y - Weierstrass.lower (R y.1) y.2‖ ≤ C * ‖y.2‖^k := by
  let L := (finBasis ℂ E).equivFun.toContinuousLinearEquiv
  let g := fun x : Vec (finrank ℂ E) × ℂ => (L.symm x.1, x.2)
  have hg : AnalyticAt ℂ g 0 := ((L.symm.analyticAt _).comp analyticAt_fst).prod analyticAt_snd
  obtain ⟨R, Q, hR, hQ, he⟩ := Weierstrass.division (m := k) (hf.comp_of_eq hg (by simp [g]))
  let u := fun x : E => (L x, (0 : Vec k))
  have hu : AnalyticAt ℂ u 0 := (L.analyticAt _).prod analyticAt_const
  have hu₀ : u 0 = 0 := by simp [u]
  let v := fun y : E × ℂ => (u y.1, y.2)
  have hv : Tendsto v (𝓝 0) (𝓝 0) := by
    have h : AnalyticAt ℂ v 0 := (hu.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd
    simpa [v, hu₀] using h.continuousAt.tendsto
  refine ⟨R ∘ u, hR.comp_of_eq hu hu₀, ‖Q 0‖ + 1, by positivity, ?_⟩
  have hb := hQ.continuousAt.norm.tendsto.eventually (gt_mem_nhds (lt_add_one ‖Q 0‖))
  filter_upwards [hv.eventually he, hv.eventually hb] with y hy hq
  change f (L.symm (L y.1), y.2) = Weierstrass.lower (R (u y.1)) y.2 +
    Weierstrass.monic 0 y.2 * Q (v y) at hy
  rw [L.symm_apply_apply, Prod.mk.eta, Weierstrass.monic_zero] at hy
  rw [hy, Function.comp_apply, add_sub_cancel_left, norm_mul, norm_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right hq.le (by positivity)

private def term {d k : ℕ} (x : Vec d) (e : Fin d → Fin k) : ℂ :=
  ∏ i, (x i)^(e i).val

private theorem truncate_box (k : ℕ) {d : ℕ} {f : E × Vec d → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ b : (Fin d → Fin k) → E → ℂ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ y in 𝓝 0, ‖f y - ∑ e, b e y.1 * term y.2 e‖ ≤ C * ‖y.2‖^k := by
  induction d with
  | zero =>
    refine ⟨fun _ x => f (x, 0), 0, le_rfl, .of_forall fun y => ?_⟩
    have he : (y.1, ![]) = y := Prod.ext rfl (Subsingleton.elim ..)
    simp [term, he]
  | succ d ih =>
    let u := fun y : (E × Vec d) × ℂ => (y.1.1, (Fin.cons y.2 y.1.2 : Vec (d+1)))
    have hu : AnalyticAt ℂ u 0 := by
      refine (analyticAt_fst.comp analyticAt_fst).prod (analyticAt_pi_iff.mpr ?_)
      refine Fin.cases analyticAt_snd fun i => ?_
      exact analyticAt_pi_iff.mp (analyticAt_snd.comp analyticAt_fst) i
    have hu₀ : u 0 = 0 := Prod.ext rfl (funext (Fin.cases rfl fun _ => rfl))
    obtain ⟨R, hR, D, hD, he⟩ := truncate_one k (hf.comp_of_eq hu hu₀)
    choose b C hC hc using fun i => ih (analyticAt_pi_iff.mp hR i)
    let v := fun y : E × Vec (d+1) => (y.1, Fin.tail y.2)
    have hv : Tendsto v (𝓝 0) (𝓝 0) :=
      (continuous_fst.prodMk (continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd)).tendsto 0
    have hs : Tendsto (fun y : E × Vec (d+1) => y.2 0) (𝓝 0) (𝓝 0) :=
      ((continuous_apply 0).comp continuous_snd).tendsto 0
    let a := fun e : Fin (d+1) → Fin k => b (e 0) (Fin.tail e)
    refine ⟨a, D + ∑ i, C i, add_nonneg hD (Finset.sum_nonneg fun i _ => hC i), ?_⟩
    filter_upwards [(hv.prodMk_nhds hs).eventually he, hv.eventually (eventually_all.mpr hc),
      hs.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with y hy ht hz
    let z := y.2 0
    let P i := ∑ e, b i e y.1 * term (Fin.tail y.2) e
    have hsum : (∑ e, a e y.1 * term y.2 e) = Weierstrass.lower P z := by
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d+1) => Fin k)), Fintype.sum_prod_type]
      unfold Weierstrass.lower P
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      change b i e y.1 * term y.2 (Fin.cons i e) = _
      rw [term, Fin.prod_univ_succ]
      change _ * (z^i.val * term (Fin.tail y.2) e) = _
      ring
    have hn : ‖Fin.tail y.2‖ ≤ ‖y.2‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm _ i.succ
    have htail : ‖Weierstrass.lower (R (v y)) z - Weierstrass.lower P z‖ ≤ (∑ i, C i) * ‖y.2‖^k := by
      rw [Weierstrass.lower, Weierstrass.lower, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [← sub_mul, norm_mul, norm_pow]
      refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz).le)).trans ?_
      exact (ht i).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn _) (hC i))
    change ‖f (y.1, Fin.cons (y.2 0) (Fin.tail y.2)) - Weierstrass.lower (R (v y)) z‖ ≤ D * ‖z‖^k at hy
    rw [Fin.cons_self_tail, Prod.mk.eta] at hy
    rw [hsum, add_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Weierstrass.lower (R (v y)) z) _).trans (add_le_add ?_ htail)
    exact hy.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ 0) _) hD)

/-- Weights need only be bounded on the sample. Taylor coefficients
are common to the entire sample because the auxiliary parameter is fixed. -/
theorem multi_taylor {d N : ℕ} {A : Type} [Fintype A] (k : ℕ)
    {g : A → Fin N → E × Vec d → ℂ} (hg : ∀ a j, AnalyticAt ℂ (g a j) 0) :
    ∃ U ∈ 𝓝 (0 : E × Vec d), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (I : Type) [Fintype I] (x : E) (t : I → Vec d) (b : I → Vec N) (ρ W : ℝ),
        (∀ i, (x,t i) ∈ U) → (∀ i j, ‖t i - t j‖ ≤ ρ) → (∀ i, ‖b i‖ ≤ W) →
        ∃ P : A → I → ℂ, finrank ℂ (Submodule.span ℂ (range P)) ≤ N * k^d ∧
          ∀ a i, ‖(∑ j, b i j * g a j (x,t i)) - P a i‖ ≤ W * C * ρ^k := by
  classical
  let F := fun z : (E × Vec d) × Vec d => (z.1.1, z.1.2 + z.2)
  have hF : AnalyticAt ℂ F 0 :=
    (analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).add analyticAt_snd)
  choose c D hD he using fun a j => truncate_box k ((hg a j).comp_of_eq hF (by simp [F]))
  let V := fun z : (E × Vec d) × (E × Vec d) => (z.1, z.2.2 - z.1.2)
  have hv : Tendsto V (𝓝 0) (𝓝 0) := by
    have h : Continuous V := continuous_fst.prodMk
      ((continuous_snd.comp continuous_snd).sub (continuous_snd.comp continuous_fst))
    simpa [V] using h.tendsto 0
  obtain ⟨U, hU, U', hU', h⟩ := mem_nhds_prod_iff.mp
    (hv.eventually (eventually_all.mpr fun a => eventually_all.mpr (he a)))
  let C := ∑ a, ∑ j, D a j
  have hn a : 0 ≤ ∑ j, D a j := Finset.sum_nonneg fun j _ => hD a j
  refine ⟨U ∩ U', inter_mem hU hU', C, Finset.sum_nonneg fun a _ => hn a, ?_⟩
  intro I _ x t b ρ W hu ht hb
  cases isEmpty_or_nonempty I
  · refine ⟨0, ?_, fun _ i => isEmptyElim i⟩
    rw [show Submodule.span ℂ (range (0 : A → I → ℂ)) = ⊥ from Subsingleton.elim .., finrank_bot]
    exact Nat.zero_le _
  let i₀ := Classical.choice (inferInstance : Nonempty I)
  let s := t i₀
  have hW := (norm_nonneg _).trans (hb i₀)
  have hρ := (norm_nonneg _).trans (ht i₀ i₀)
  let Y := fun (l : Fin N × (Fin d → Fin k)) i => b i l.1 * term (t i - s) l.2
  let P a := ∑ l, c a l.1 l.2 (x,s) • Y l
  refine ⟨P, ?_, fun a i => ?_⟩
  · have hl : Submodule.span ℂ (range P) ≤ Submodule.span ℂ (range Y) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self l))
    exact (Submodule.finrank_mono hl).trans ((finrank_range_le_card Y).trans_eq (by simp))
  let R j := ∑ e, c a j e (x,s) * term (t i - s) e
  have hp : P a i = ∑ j, b i j * R j := by
    simp only [P, Y, R, Fintype.sum_prod_type, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e _ => mul_left_comm _ _ _
  have hr j : ‖g a j (x,t i) - R j‖ ≤ D a j * ρ^k := by
    have hw := h (show ((x,s),(x,t i)) ∈ U ×ˢ U' from ⟨(hu i₀).1,(hu i).2⟩) a j
    change ‖g a j (x,s + (t i - s)) - R j‖ ≤ D a j * ‖t i - s‖^k at hw
    rw [add_sub_cancel] at hw
    exact hw.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (ht i i₀) _) (hD a j))
  rw [hp, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, W * (D a j * ρ^k) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [← mul_sub, norm_mul]
      exact mul_le_mul ((norm_le_pi_norm _ _).trans (hb i)) (hr j) (norm_nonneg _) hW
    _ ≤ W * C * ρ^k := by
      rw [← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun a _ => hn a) (Finset.mem_univ a)) hW) (pow_nonneg hρ _)

end
end ZilberPink.Coordinates.HorizontalDimension

/-! ## Polynomial cuts on small boxes of free variables -/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set IncidenceCount MvPolynomial
open scoped Topology
noncomputable section

variable {n : ℕ}

private theorem BoundedRatios.columns {v : Vec n} {H : ℝ} (h : BoundedRatios v H)
    (J : Finset (Fin n)) (L : ℕ) :
    ∃ c : ℂ, c ≠ 0 ∧ ‖c‖ ≤ H^(L*J.card) ∧ ∀ a : Column J L,
      ∃ z : ℤ, (z : ℂ) = c * eval v (column a) ∧ ‖(z : ℂ)‖ ≤ H^(L*J.card) := by
  obtain ⟨d, hd, hb, ht⟩ := h
  choose y he hy using ht
  have hH := (norm_nonneg _).trans hb
  let c := (d : ℂ)^(L*J.card)
  refine ⟨c, pow_ne_zero _ (Int.cast_ne_zero.mpr hd), ?_, fun a => ?_⟩
  · rw [show ‖c‖ = ‖(d : ℂ)‖^(L*J.card) by exact norm_pow ..]
    exact pow_le_pow_left₀ (norm_nonneg _) hb _
  let b := fun j : J => d^(L-(a j).val) * (y j)^(a j).val
  have hj (j : J) : L - (a j).val + (a j).val = L := Nat.sub_add_cancel (Nat.le_of_lt_succ (a j).isLt)
  have heq (j : J) : (b j : ℂ) = (d : ℂ)^L * (v j)^(a j).val := by
    rw [show b j = _ * _ from rfl, Int.cast_mul, Int.cast_pow, Int.cast_pow, ← he, mul_pow,
      ← mul_assoc, ← pow_add, hj]
  have hle (j : J) : ‖(b j : ℂ)‖ ≤ H^L := by
    rw [show b j = _ * _ from rfl, Int.cast_mul, Int.cast_pow, Int.cast_pow, norm_mul, norm_pow, norm_pow]
    calc
      _ ≤ H^(L-(a j).val) * H^(a j).val := by gcongr; exact hy j
      _ = _ := by rw [← pow_add, hj]
  refine ⟨∏ j, b j, ?_, ?_⟩
  · simp [heq, c, column, Finset.prod_mul_distrib, pow_mul]
  rw [Int.cast_prod, norm_prod]
  calc
    _ ≤ ∏ _ : J, H^L := Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hle j)
    _ = _ := by simp [pow_mul]

private theorem multi_budget (N m q d : ℕ) (hd : d < q) :
    ∃ L : ℕ, 2 * (N * (3 * (m * (L*q)) + 1)^d) ≤ (L+1)^q := by
  let K := 3*m*q+1
  let L := 2*N*K^d
  have h : 3 * (m * (L*q)) + 1 ≤ K*(L+1) := by
    unfold K
    nlinarith only [Nat.zero_le L, Nat.zero_le (m*q)]
  refine ⟨L, ?_⟩
  calc
    _ ≤ 2 * (N * (K*(L+1))^d) := by gcongr
    _ = (L+1)^d*L := by rw [mul_pow]; unfold L; ring
    _ ≤ (L+1)^(d+1) := by rw [pow_succ]; gcongr; omega
    _ ≤ (L+1)^q := Nat.pow_le_pow_right (by omega) hd

private theorem multi_threshold (A D : ℕ) (W C : ℝ) (hW : 0 ≤ W) (hC : 0 ≤ C) :
    ∃ B : ℝ, ∀ H ≥ B, let X := H^D
      let δ := X * W * C * (1/H)^(3*D+1)
      1 ≤ H ∧ 0 ≤ δ ∧ δ ≤ 1 ∧ (4*((A:ℝ)+1)*(X+1))^2 * δ < 1 := by
  let K := (8*((A:ℝ)+1))^2 * W * C
  refine ⟨K+1, ?_⟩
  intro H hH X δ
  have h₁ : 1 ≤ H := (le_add_of_nonneg_left (by positivity : 0 ≤ K)).trans hH
  have hX : 1 ≤ X := one_le_pow₀ h₁
  have hδ : 0 ≤ δ := by positivity
  have hs : (4*((A:ℝ)+1)*(X+1))^2 * δ < 1 := by
    calc
      _ ≤ (8*((A:ℝ)+1)*X)^2 * δ := by
        have h : 4*((A:ℝ)+1)*(X+1) ≤ 8*((A:ℝ)+1)*X := by
          nlinarith only [hX, mul_nonneg (Nat.cast_nonneg A : (0:ℝ) ≤ A) (sub_nonneg.mpr hX)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 2) hδ
      _ = K / H := by
        have he : H^(3*D+1) = X^3 * H := by rw [pow_succ, mul_comm 3 D, pow_mul]
        unfold δ K
        rw [one_div_pow, he]
        field_simp
      _ < 1 := (div_lt_one (by positivity)).mpr ((lt_add_one K).trans_le hH)
  have h : 1 ≤ (4*((A:ℝ)+1)*(X+1))^2 := by
    apply one_le_pow₀
    exact one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) A]) (by linarith)
  exact ⟨h₁,hδ,(le_mul_of_one_le_left hδ h).trans hs.le,hs⟩

/-- The degree is chosen before the analytic functions. All samples on the
same parameter fiber, with free coordinates of diameter at most `1/H`, are
cut by a nonzero polynomial in the specified coordinates. -/
theorem multi_cut {d p : ℕ} (N m : ℕ) (J : Finset (Fin n)) (hJ : d < J.card) :
    ∃ L : ℕ, ∀ g : Column J L → Fin N → Vec p × Vec d → ℂ,
      (∀ a j, AnalyticAt ℂ (g a j) 0) → ∀ W : ℝ, ∃ U ∈ 𝓝 (0 : Vec p × Vec d),
      ∃ B : ℝ, ∀ H ≥ B, ∀ (I : Type) [Fintype I] (x : Vec p)
        (t : I → Vec d) (v : I → Vec n) (b : I → Vec N),
        (∀ i, (x,t i) ∈ U) → (∀ i j, ‖t i - t j‖ ≤ 1/H) → (∀ i, ‖b i‖ ≤ W) →
        (∀ i, BoundedRatios (v i) (H^m)) →
        (∀ a i, eval (v i) (column a) = ∑ j, b i j * g a j (x,t i)) → Dependent v (n*L) J := by
  classical
  obtain ⟨L, hL⟩ := multi_budget N m J.card d hJ
  let D := m * (L*J.card)
  let k := 3*D+1
  let A := Column J L
  have hh : 2 * (N * k^d) ≤ Fintype.card A := by rwa [column_card]
  have ha : 0 < Fintype.card A := by rw [column_card]; positivity
  refine ⟨L, fun g hg W => ?_⟩
  obtain ⟨U, hU, C, hC, h⟩ := multi_taylor k hg
  obtain ⟨B, hB⟩ := multi_threshold (Fintype.card A) D |W| C (abs_nonneg _) hC
  refine ⟨U, hU, B, ?_⟩
  intro H hH I _ x t v b hu ht hb hv he
  obtain ⟨h₁, hδ, hδ', hs⟩ := hB H hH
  have hX : 1 ≤ H^D := one_le_pow₀ h₁
  have hc (i) := (hv i).columns J L
  simp only [← pow_mul] at hc
  choose c hc₀ hc' M hM hb' using hc
  let w := fun i => c i • b i
  have hw i : ‖w i‖ ≤ H^D * |W| := by
    rw [show ‖w i‖ = _ from norm_smul (c i) (b i)]
    exact mul_le_mul (hc' i) ((hb i).trans (le_abs_self _)) (norm_nonneg _) (zero_le_one.trans hX)
  obtain ⟨P, hp, he'⟩ := h I x t w _ _ hu ht hw
  have herror (a : A) i : ‖(M i a : ℂ) - P a i‖ ≤ H^D * |W| * C * (1/H)^k := by
    rw [hM, he, Finset.mul_sum]
    simpa only [w, Pi.smul_apply, smul_eq_mul, mul_assoc] using he' a i
  have hn := dependent_of_approx (fun a i => M i a) P ha hX hδ hδ' (fun a i => hb' i a)
    herror hp hh hs
  apply dependent_of_columns
  obtain ⟨u, hu, hu'⟩ := Fintype.not_linearIndependent_iff.mp hn
  refine Fintype.not_linearIndependent_iff.mpr ⟨u, ?_, hu'⟩
  funext i
  apply mul_left_cancel₀ (hc₀ i)
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, hM,
    Finset.mul_sum, mul_left_comm (c i)] using congrFun hu i

end
end ZilberPink.Coordinates.HorizontalDimension

/-! ## Cutting sheets with fewer free variables than target coordinates -/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set Filter IncidenceCount
open scoped Topology
open private bucket bucket_lt bucket_dist from ZilberPink.LineApproxBoxes
noncomputable section

variable {I : Type}

private theorem grid_cover {d : ℕ} (E : Finset I) (u : I → Vec d) (hu : ∀ i ∈ E, ‖u i‖ ≤ 1)
    {H : ℝ} (hH : 8 ≤ H) :
    ∃ F : Finset (Finset I), (∀ A ∈ F, A ⊆ E) ∧ (∀ i ∈ E, ∃ A ∈ F, i ∈ A) ∧
      (F.card : ℝ) ≤ H^(4*d) ∧ ∀ A ∈ F, ∀ i ∈ A, ∀ j ∈ A, ‖u i - u j‖ ≤ 1/H := by
  classical
  have hpos : 0 < H := by linarith
  let M := ⌈2 * H⌉₊
  let K := 2 * 1 * M + 1
  have hM : 2 * H ≤ M := Nat.le_ceil _
  have hK : (K : ℝ) ≤ H^2 := by
    have hm : (M : ℝ) < 2 * H + 1 := Nat.ceil_lt_add_one (by positivity)
    unfold K
    push_cast
    nlinarith
  let D := Finset.range K
  let G := Fintype.piFinset (fun _ : Fin d => D ×ˢ D)
  let label i j := (bucket 1 M (u i j).re, bucket 1 M (u i j).im)
  let F t := E.filter fun i => label i = t
  have hn i (hi : i ∈ E) j : ‖u i j‖ ≤ (1 : ℕ) := by
    simpa using (norm_le_pi_norm (u i) j).trans (hu i hi)
  have hr i hi j := (Complex.abs_re_le_norm (u i j)).trans (hn i hi j)
  have hm i hi j := (Complex.abs_im_le_norm (u i j)).trans (hn i hi j)
  refine ⟨G.image F, ?_, ?_, ?_, ?_⟩
  · rintro A hA
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hA
    exact Finset.filter_subset _ _
  · intro i hi
    have hl : label i ∈ G := Fintype.mem_piFinset.mpr fun j => Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (bucket_lt _ _ (hr i hi j)), Finset.mem_range.mpr (bucket_lt _ _ (hm i hi j))⟩
    exact ⟨F (label i), Finset.mem_image_of_mem F hl, Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
  · have he : G.card = (K*K)^d := by simp [G, D, Fintype.card_piFinset]
    calc
      _ ≤ (G.card : ℝ) := Nat.cast_le.mpr Finset.card_image_le
      _ ≤ (H^2 * H^2)^d := by rw [he, Nat.cast_pow, Nat.cast_mul]; gcongr
      _ = _ := by rw [← pow_add, ← pow_mul]
  intro A hA i hi j hj
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨hi,hei⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj,hej⟩ := Finset.mem_filter.mp hj
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro l
  have he := congrFun (hei.trans hej.symm) l
  have h₁ := bucket_dist 1 M (hr i hi l) (hr j hj l) (congrArg Prod.fst he)
  have h₂ := bucket_dist 1 M (hm i hi l) (hm j hj l) (congrArg Prod.snd he)
  have h₃ := mul_le_mul_of_nonneg_right (Complex.norm_le_abs_re_add_abs_im (u i l - u j l))
    (Nat.cast_nonneg (α := ℝ) M)
  rw [Complex.sub_re, Complex.sub_im, add_mul] at h₃
  have h₄ := mul_le_mul_of_nonneg_left hM (norm_nonneg (u i l - u j l))
  rw [Pi.sub_apply, le_div_iff₀ hpos]
  linarith

variable {p n s : ℕ} {l : Filter I} {a : I → Vec p} {x : I → Vec n}
  {S : Set (Vec p × Vec n)} {f : Vec n → Vec s}

private theorem sheet_cut (T : Weierstrass.Sheets l a x S) (hx : Tendsto x l (𝓝 0))
    (hf : AnalyticAt ℂ f 0) (m : ℕ) (J : Finset (Fin s)) (hJ : T.d < J.card) :
    ∃ U ∈ l, ∃ b : ℕ, ∃ B : ℝ, ∀ H ≥ B, ∀ E : Finset I,
      (∀ i ∈ E, i ∈ U) → (∀ i ∈ E, ∀ j ∈ E, a i = a j) →
      (∀ i ∈ E, ∀ j ∈ E, ‖T.free (x i) - T.free (x j)‖ ≤ 1/H) →
      (∀ i ∈ E, BoundedRatios (f (x i)) (H^m)) → Dependent (fun t : E => f (x t.val)) b J := by
  classical
  obtain ⟨L,hL⟩ := multi_cut (p := T.k) T.N m J hJ
  let y (e : Column J L) (z : Vec p × Vec n) := MvPolynomial.eval (f z.2) (column e)
  have hy e : AnalyticAt ℂ (y e) 0 :=
    (AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp hf) (column e)).comp_of_eq analyticAt_snd rfl
  choose g hg he using fun e => T.expand (y e) (hy e)
  let W := ‖T.weight 0‖ + 1
  let t := T.free ∘ x
  have ht : Tendsto t l (𝓝 0) := by simpa using (T.free.continuous.tendsto 0).comp hx
  obtain ⟨U,hU,B,hB⟩ := hL (fun e j z => g e z j) (fun e => analyticAt_pi_iff.mp (hg e)) W
  have h₁ := (T.center.prodMk_nhds ht).eventually hU
  have h₂ := ((T.cont.norm.tendsto 0).comp hx).eventually (gt_mem_nhds (lt_add_one ‖T.weight 0‖))
  have h₃ : ∀ᶠ i in l, ∀ e, y e (a i,x i) = ∑ j, T.weight (x i) j * g e (T.param (a i),t i) j := by
    filter_upwards [T.lift, eventually_all.mpr he] with i hi h e
    simpa only [hi.2.1, t, Function.comp_apply] using (h e).self_of_nhds
  refine ⟨_,h₁.and (h₂.and h₃), s*L,B,fun H hH E hu ha hd hh => ?_⟩
  obtain ⟨z,hz⟩ : ∃ z, ∀ i ∈ E, T.param (a i) = z := by
    rcases E.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · exact ⟨0,by simp⟩
    exact ⟨_,fun j hj => congrArg T.param (ha j hj i hi)⟩
  refine hB H hH E z (fun i => t i.val) _ (fun i => T.weight (x i.val)) ?_
    (fun i j => hd i i.property j j.property) (fun i => (hu i i.property).2.1.le)
    (fun i => hh i i.property) ?_
  · intro i
    rw [← hz i i.property]
    exact (hu i i.property).1
  intro e i
  rw [← hz i i.property]
  exact (hu i i.property).2.2 e

/-- The threshold and degree are uniform in the parameter of a fiber.
One grid in the free variables works simultaneously for all coordinate sets. -/
theorem sheets_cover (T : Weierstrass.Sheets l a x S) (hx : Tendsto x l (𝓝 0))
    (hf : AnalyticAt ℂ f 0) {q : ℕ} (hd : T.d < q) (m : ℕ) :
    ∃ U ∈ l, ∃ b : ℕ, ∃ B : ℝ, ∀ H ≥ B, ∀ E : Finset I,
      (∀ i ∈ E, i ∈ U) → (∀ i ∈ E, ∀ j ∈ E, a i = a j) →
      (∀ i ∈ E, BoundedRatios (f (x i)) (H^m)) →
      ∃ F : Finset (Finset I), (∀ A ∈ F, A ⊆ E) ∧ (∀ i ∈ E, ∃ A ∈ F, i ∈ A) ∧
        (F.card : ℝ) ≤ H^(4*q+4) ∧ ∀ A ∈ F, ∀ J : Finset (Fin s), q ≤ J.card →
          Dependent (fun t : A => f (x t.val)) b J := by
  let K := {J : Finset (Fin s) // q ≤ J.card}
  choose V hV D B h using fun J : K => sheet_cut T hx hf m J.val (hd.trans_le J.property)
  obtain ⟨b,hb⟩ := (finite_range D).bddAbove
  obtain ⟨C,hC⟩ := (finite_range B).bddAbove
  have ht : Tendsto (T.free ∘ x) l (𝓝 0) := by simpa using (T.free.continuous.tendsto 0).comp hx
  have hu := ht.eventually (Metric.ball_mem_nhds 0 zero_lt_one)
  refine ⟨_, hu.and (eventually_all.mpr hV), b, max 8 C, fun H hH E hE ha hr => ?_⟩
  have h₁ := (le_max_left 8 C).trans hH
  obtain ⟨F,hF,hcover,hcard,hdiam⟩ := grid_cover E (T.free ∘ x)
    (fun i hi => (mem_ball_zero_iff.mp (hE i hi).1).le) h₁
  refine ⟨F,hF,hcover,hcard.trans (pow_le_pow_right₀ (by linarith) (by omega)), ?_⟩
  intro A hA J hJ
  let j : K := ⟨J,hJ⟩
  have hB := (hC (mem_range_self j)).trans ((le_max_right 8 C).trans hH)
  have he := hF A hA
  obtain ⟨P,hn,hdeg,hv,hp⟩ := h j H hB A (fun i hi => (hE i (he hi)).2 j)
    (fun i hi k hk => ha i (he hi) k (he hk)) (hdiam A hA) (fun i hi => hr i (he hi))
  exact ⟨P,hn,hdeg.trans (hb (mem_range_self j)),hv,hp⟩

end
end ZilberPink.Coordinates.HorizontalDimension
