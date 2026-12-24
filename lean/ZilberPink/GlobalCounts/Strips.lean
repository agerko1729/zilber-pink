import ZilberPink.CompactCounts.Cuts

/-!
# Exponential relations on a strip

At a sample, `(u i)⁻¹` is a logarithm of `t i` with bounded imaginary
part. Restrict an integral combination of these logarithms to a strip
of fixed width in the real direction. Subtract the strip center so the
argument of the exponential stays in a compact set. Encoding the center
and its exponential as ratios of bounded parameters then reduces the
count to one fewer logarithm.
-/

namespace ZilberPink.Coordinates.HorizontalDimension.MultiLog
open Filter Set ComplexGerms
open scoped Topology
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {k s j l : ℕ}

/-- Exponential relation for one integral combination of the inverse coordinates. -/
def Equation (c : Fin k → ℤ) (t u : Vec k) : Prop :=
  Complex.exp (∑ i, (c i : ℂ) * (u i)⁻¹) = ∏ i, t i ^ (c i)

/-- Each independent exponential relation permits one extra unit of
algebraic dimension in the test for constancy. -/
def Stationary (W : Set E) (v : E → Vec j) (w : E → Vec s) (p : E → Vec l)
    (t u : E → Vec k) (y : E) : Prop :=
  ∀ {d q : ℕ} {g : Vec d → E}, AnalyticAt ℂ g 0 → g 0 = y →
    (∀ᶠ z in 𝓝 0, g z ∈ W) → Function.Injective (fderiv ℂ g 0) →
    (∀ᶠ z in 𝓝 0, p (g z) = p (g 0)) → DimAtMost (𝓝 0) (w ∘ g) q →
    ∀ {b : ℕ} (a : Fin b → Fin k → ℤ), LinearIndependent ℚ (fun i j => (a i j : ℚ)) →
      (∀ᶠ z in 𝓝 0, ∀ i, Equation (a i) (t (g z)) (u (g z))) → q+k ≤ d+b →
      ∀ᶠ z in 𝓝 0, v (g z) = v (g 0)

/-- The exponent is uniform in the height exponent and the compact model. -/
def CompactBound (k s e : ℕ) : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {j l : ℕ} {K S : Set E} {v : E → Vec j} {w : E → Vec s} {p : E → Vec l} {t u : E → Vec k},
    IsCompact K → S ⊆ K →
    (∀ z ∈ K, AnalyticAt ℂ v z) → (∀ z ∈ K, AnalyticAt ℂ w z) →
    (∀ z ∈ K, AnalyticAt ℂ p z) → (∀ z ∈ K, AnalyticAt ℂ t z) →
    (∀ z ∈ K, AnalyticAt ℂ u z) → ∀ R : ℝ,
    (∀ z ∈ S, ∀ i, u z i ≠ 0 ∧ Complex.exp ((u z i)⁻¹) = t z i ∧ |((u z i)⁻¹).im| ≤ R) →
    (∀ z ∈ K, ∃ W : Set E, ZerosAt W z ∧ (∀ᶠ y in 𝓝 z, y ∈ S → y ∈ W) ∧
      (∀ᶠ y in 𝓝 z, y ∈ S → Stationary W v w p t u y)) → ∀ m : ℕ,
    ∃ B : ℝ, 1 ≤ B ∧ ∀ H ≥ B, ∀ {I : Type} (x : I → E) (F : Finset I),
      (∀ i∈F, x i ∈ S) → Cuts.Single (p ∘ x) F → (∀ i∈F, BoundedRatios (w (x i)) (H^m)) →
      InjOn (v ∘ x) F → (F.card : ℝ) ≤ B * H^e

private def extend {b : ℕ} (i : Fin (k+1)) (c : Fin (k+1) → ℤ) (a : Fin b → Fin k → ℤ) :
    Fin (b+1) → Fin (k+1) → ℤ := Fin.cons c (fun z => i.insertNth 0 (a z))

private theorem independent_extend {b : ℕ} (i : Fin (k+1)) (c : Fin (k+1) → ℤ)
    (hc : c i ≠ 0) (a : Fin b → Fin k → ℤ) (ha : LinearIndependent ℚ (fun z l => (a z l : ℚ))) :
    LinearIndependent ℚ (fun z l => (extend i c a z l : ℚ)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg
  rw [Fin.sum_univ_succ] at hg
  have h₀ : g 0 = 0 := by
    have h := congrFun hg i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, extend, Fin.cons_zero,
      Fin.cons_succ, Fin.insertNth_apply_same, Int.cast_zero, mul_zero, Finset.sum_const_zero,
      add_zero, Pi.zero_apply] at h
    exact (mul_eq_zero.mp h).resolve_right (by exact_mod_cast hc)
  rw [h₀, zero_smul, zero_add] at hg
  have hs : ∀ z : Fin b, g z.succ = 0 := by
    apply Fintype.linearIndependent_iff.mp ha
    funext l
    simpa only [Pi.smul_apply, Finset.sum_apply, extend, Fin.cons_succ, Fin.insertNth_apply_succAbove,
      Pi.zero_apply] using congrFun hg (i.succAbove l)
  exact Fin.cases h₀ hs

private theorem equation_insert (i : Fin (k+1)) (a : Fin k → ℤ) (t u : Vec (k+1)) :
    Equation (i.insertNth 0 a) t u ↔ Equation a (t ∘ i.succAbove) (u ∘ i.succAbove) := by
  unfold Equation
  rw [Fin.sum_univ_succAbove _ i, Fin.prod_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Int.cast_zero, zero_mul,
    zero_add, zpow_zero, one_mul, Function.comp_apply]

private def value (c : Fin k → ℤ) (u : Vec k) := ∑ i, (c i : ℂ)*(u i)⁻¹

private def mon (c : Fin k → ℤ) (t : Vec k) := ∏ i, t i ^ (c i).toNat

private theorem equation_iff (c : Fin k → ℤ) {t u : Vec k} (ht : ∀ i, t i ≠ 0) :
    Equation c t u ↔ Complex.exp (value c u) * mon (-c) t = mon c t := by
  have h (i : Fin k) : t i ^ (c i) = t i ^ (c i).toNat / t i ^ (-c i).toNat := by
    have he := zpow_sub₀ (ht i) (c i).toNat (-c i).toNat
    rw [show ((c i).toNat : ℤ) - ((-c i).toNat : ℤ) = c i by omega] at he
    simpa only [zpow_natCast] using he
  have hn : mon (-c) t ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (ht i))
  change Complex.exp (value c u) = _ ↔ _
  simp only [h, Finset.prod_div_distrib]
  exact eq_div_iff hn

private def den (u : Vec k) := ∏ i, u i

private def num (c : Fin k → ℤ) (u : Vec k) :=
  ∑ i, (c i : ℂ) * ∏ j ∈ Finset.univ.erase i, u j

private theorem num_eq (c : Fin k → ℤ) {u : Vec k} (hu : ∀ i, u i ≠ 0) :
    num c u = value c u * den u := by
  unfold num value den
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.mul_prod_erase _ u hi, mul_assoc, inv_mul_cancel_left₀ (hu i)]

private def Valid (a : Vec 4) : Prop :=
  a 1 ≠ 0 ∧ a 3 ≠ 0 ∧ a 3 * Complex.exp (a 0 / a 1) = a 2

private theorem center (z : ℂ) : ∃ a : Vec 4, ‖a‖ ≤ 1 ∧ Valid a ∧ a 0 / a 1 = z := by
  have h (z : ℂ) : ∃ a b : ℂ, ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ b ≠ 0 ∧ b*z = a := by
    by_cases hz : ‖z‖ ≤ 1
    · exact ⟨z,1,hz,norm_one.le,one_ne_zero,one_mul _⟩
    have hn := norm_pos_iff.mp (zero_lt_one.trans (lt_of_not_ge hz))
    exact ⟨1,z⁻¹,norm_one.le,by rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_not_ge hz),
      inv_ne_zero hn,inv_mul_cancel₀ hn⟩
  obtain ⟨a,b,ha,hb,hb',he⟩ := h z
  obtain ⟨c,d,hc,hd,hd',hf⟩ := h (Complex.exp z)
  have hz : a / b = z := (div_eq_iff hb').mpr (he.symm.trans (mul_comm ..))
  refine ⟨![a,b,c,d], (pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_, ⟨hb',hd',?_⟩, hz⟩
  · intro i
    fin_cases i <;> assumption
  change d * Complex.exp (a / b) = c
  rwa [hz]

/-- Clear the poles in both identities at a strip center and its exponential. -/
private def System (c : Fin k → ℤ) (t u : Vec k) (a : Vec 4) (δ : ℂ) : Prop :=
  a 1 * num c u = (a 0 + a 1 * δ) * den u ∧
  a 2 * Complex.exp δ * mon (-c) t = a 3 * mon c t

private theorem system_iff {c : Fin k → ℤ} {t u : Vec k} {a : Vec 4} {δ : ℂ}
    (ha : Valid a) (ht : ∀ i, t i ≠ 0) (hu : ∀ i, u i ≠ 0) :
    System c t u a δ ↔ δ = value c u - a 0 / a 1 ∧ Equation c t u := by
  have hd : den u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  have hh : a 1 * num c u = (a 0 + a 1 * δ) * den u ↔ δ = value c u - a 0 / a 1 := by
    rw [num_eq c hu, ← mul_assoc, mul_left_inj' hd]
    have h := mul_div_cancel₀ (a 0) ha.1
    constructor
    · intro he
      apply mul_left_cancel₀ ha.1
      linear_combination h - he
    · intro he
      rw [he, mul_sub, h, add_sub_cancel]
  unfold System
  rw [hh, equation_iff c ht]
  apply and_congr_right
  intro hδ
  rw [← ha.2.2, mul_assoc (a 3), ← Complex.exp_add, hδ, add_sub_cancel,
    mul_assoc, mul_right_inj' ha.2.1]

private abbrev Aug (E : Type) := E × Vec 4 × ℂ

private def zeros (c : Fin k → ℤ) (t u : E → Vec k) : Set (Aug E) :=
  {z | System c (t z.1) (u z.1) z.2.1 z.2.2}

private theorem analytic_zeros (c : Fin k → ℤ) {t u : E → Vec k} {z : Aug E}
    (ht : AnalyticAt ℂ t z.1) (hu : AnalyticAt ℂ u z.1) : ZerosAt (zeros c t u) z := by
  have h (i : Fin 4) : AnalyticAt ℂ (fun z : Aug E => z.2.1 i) z :=
    analyticAt_pi_iff.mp (analyticAt_fst.comp analyticAt_snd) i
  have hδ : AnalyticAt ℂ (fun z : Aug E => z.2.2) z := analyticAt_snd.comp analyticAt_snd
  have hprod (F : Finset (Fin k)) : AnalyticAt ℂ (fun z : Aug E => ∏ i ∈ F, u z.1 i) z :=
    Finset.analyticAt_fun_prod _ fun i _ => analyticAt_pi_iff.mp (hu.comp analyticAt_fst) i
  have hn : AnalyticAt ℂ (fun z : Aug E => num c (u z.1)) z :=
    Finset.analyticAt_fun_sum _ fun _ _ => analyticAt_const.mul (hprod _)
  have hm (b : Fin k → ℤ) : AnalyticAt ℂ (fun z : Aug E => mon b (t z.1)) z :=
    Finset.analyticAt_fun_prod _ fun i _ => (analyticAt_pi_iff.mp (ht.comp analyticAt_fst) i).pow _
  have h₁ := ((h 1).mul hn).sub (((h 0).add ((h 1).mul hδ)).mul (hprod Finset.univ))
  have h₂ := (((h 2).mul hδ.cexp).mul (hm (-c))).sub ((h 3).mul (hm c))
  apply ((ZerosAt.zero h₁).inter (ZerosAt.zero h₂)).congr
  exact .of_forall fun _ => and_congr sub_eq_zero sub_eq_zero

private def param (p : E → Vec l) (z : Aug E) := Fin.append (p z.1) z.2.1

private def omitRow (i : Fin (k+1)) (t : E → Vec (k+1)) (z : Aug E) := t z.1 ∘ i.succAbove

private theorem Stationary.augmented {v : E → Vec j} {w : E → Vec s} {p : E → Vec l}
    {t u : E → Vec (k+1)} {W : Set E} {y : Aug E} (hy : Stationary W v w p t u y.1)
    (ht : AnalyticAt ℂ t y.1) (hu : AnalyticAt ℂ u y.1) (ha : Valid y.2.1)
    (hn : ∀ i, t y.1 i ≠ 0 ∧ u y.1 i ≠ 0) {c : Fin (k+1) → ℤ} {i : Fin (k+1)} (hi : c i ≠ 0) :
    Stationary (Prod.fst ⁻¹' W ∩ zeros c t u) (v ∘ Prod.fst) (w ∘ Prod.fst)
      (param p) (omitRow i t) (omitRow i u) y := by
  intro d q g hg hg₀ hW hinj hp hd b a hli he hq
  subst y
  let x := Prod.fst ∘ g
  let α := (g 0).2.1
  have hx : AnalyticAt ℂ x 0 := analyticAt_fst.comp hg
  have hu' : AnalyticAt ℂ u (x 0) := hu
  have ht' : AnalyticAt ℂ t (x 0) := ht
  have hne : ∀ᶠ z in 𝓝 0, ∀ i, t (x z) i ≠ 0 ∧ u (x z) i ≠ 0 :=
    eventually_all.mpr fun i =>
      ((analyticAt_pi_iff.mp (ht'.comp hx) i).continuousAt.eventually_ne (hn i).1).and
        ((analyticAt_pi_iff.mp (hu'.comp hx) i).continuousAt.eventually_ne (hn i).2)
  let X (z : E) := (z, α, value c (u z) - α 0 / α 1)
  have hX : AnalyticAt ℂ X (x 0) := by
    have hv : AnalyticAt ℂ (fun z => value c (u z)) (x 0) :=
      Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul ((analyticAt_pi_iff.mp hu' i).inv (hn i).2)
    exact analyticAt_id.prod (analyticAt_const.prod (hv.sub analyticAt_const))
  have h : ∀ᶠ z in 𝓝 0, g z = X (x z) ∧ p (x z) = p (x 0) ∧ Equation c (t (x z)) (u (x z)) := by
    filter_upwards [hp,hne,hW] with z hz hn hW
    have hh := (Fin.appendEquiv l 4).injective (show
      Fin.appendEquiv l 4 (p (x z), (g z).2.1) = Fin.appendEquiv l 4 (p (x 0), α) from hz)
    have hα : (g z).2.1 = α := congrArg Prod.snd hh
    have he : System c (t (x z)) (u (x z)) α (g z).2.2 := hα ▸ hW.2
    obtain ⟨hδ,he⟩ := (system_iff ha (fun i => (hn i).1) (fun i => (hn i).2)).mp he
    exact ⟨Prod.ext rfl (Prod.ext hα hδ),congrArg Prod.fst hh,he⟩
  have hD := (hX.differentiableAt.hasFDerivAt.comp 0 hx.differentiableAt.hasFDerivAt).congr_of_eventuallyEq
    (show g =ᶠ[𝓝 0] X ∘ x from h.mono fun _ hz => hz.1)
  rw [hD.fderiv] at hinj
  have hi' : Function.Injective (fderiv ℂ x 0) :=
    fun _ _ he => hinj (congrArg (fderiv ℂ X (x 0)) he)
  refine hy hx rfl (hW.mono fun _ hz => hz.1) hi' (h.mono fun _ hz => hz.2.1) hd
    (extend i c a) (independent_extend i c hi a hli) ?_ (by omega)
  filter_upwards [h,he] with z hz he j
  induction j using Fin.cases with
  | zero => exact hz.2.2
  | succ j => simpa only [extend,Fin.cons_succ,equation_insert] using he j

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
private theorem value_bound (c : Fin k → ℤ) {t u : E → Vec k} {S : Set E} {R : ℝ}
    (he : ∀ z ∈ S, ∀ i, u z i ≠ 0 ∧ Complex.exp ((u z i)⁻¹) = t z i ∧ |((u z i)⁻¹).im| ≤ R)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S)
    (hs : |∑ i, (c i : ℝ)*(Real.log ‖t x i‖ - Real.log ‖t y i‖)| ≤ 1) :
    ‖value c (u x) - value c (u y)‖ ≤ 1 + 2 * ∑ i, |(c i : ℝ)| * R := by
  have hr (z : E) (hz : z ∈ S) : (value c (u z)).re = ∑ i, (c i : ℝ) * Real.log ‖t z i‖ := by
    rw [value,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← (he z hz i).2.1, Complex.norm_exp, Real.log_exp]
    simp [Complex.mul_re]
  have hi (z : E) (hz : z ∈ S) : |(value c (u z)).im| ≤ ∑ i, |(c i : ℝ)| * R := by
    rw [value,Complex.im_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    simpa [Complex.mul_im,abs_mul] using mul_le_mul_of_nonneg_left (he z hz i).2.2 (abs_nonneg (c i : ℝ))
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im, hr x hx, hr y hy]
  simp only [mul_sub, Finset.sum_sub_distrib] at hs
  linarith [abs_sub (value c (u x)).im (value c (u y)).im, hi x hx, hi y hy]

/-- A unit-width strip in an integer combination of the log moduli costs
one fewer logarithm, uniformly in the location of the strip. -/
theorem strip [FiniteDimensional ℂ E] {e : ℕ} (hc : CompactBound k s e)
    {K S : Set E} {v : E → Vec j} {w : E → Vec s} {p : E → Vec l} {t u : E → Vec (k+1)}
    (hK : IsCompact K) (hS : S ⊆ K)
    (hv : ∀ z ∈ K, AnalyticAt ℂ v z) (hw : ∀ z ∈ K, AnalyticAt ℂ w z)
    (hp : ∀ z ∈ K, AnalyticAt ℂ p z) (ht : ∀ z ∈ K, AnalyticAt ℂ t z)
    (hu : ∀ z ∈ K, AnalyticAt ℂ u z) (R : ℝ)
    (he : ∀ z ∈ S, ∀ i, u z i ≠ 0 ∧ Complex.exp ((u z i)⁻¹) = t z i ∧ |((u z i)⁻¹).im| ≤ R)
    (hrank : ∀ z ∈ K, ∃ W : Set E, ZerosAt W z ∧ (∀ᶠ y in 𝓝 z, y ∈ S → y ∈ W) ∧
      (∀ᶠ y in 𝓝 z, y ∈ S → Stationary W v w p t u y))
    (c : Fin (k+1) → ℤ) (hne : c ≠ 0) (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ H ≥ B, ∀ {I : Type} (x : I → E) (F : Finset I),
      (∀ i∈F, x i ∈ S) → Cuts.Single (p ∘ x) F → (∀ i∈F, BoundedRatios (w (x i)) (H^m)) →
      InjOn (v ∘ x) F →
      (∀ i∈F, ∀ j∈F, |∑ l, (c l : ℝ)*(Real.log ‖t (x i) l‖ - Real.log ‖t (x j) l‖)| ≤ 1) →
      (F.card : ℝ) ≤ B * H^e := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  let D := 1 + 2 * ∑ i, |(c i : ℝ)| * R
  let K' := K ×ˢ Metric.closedBall (0 : Vec 4) 1 ×ˢ Metric.closedBall (0 : ℂ) D
  let S' := {z ∈ K' | z.1 ∈ S ∧ Valid z.2.1 ∧ z ∈ zeros c t u}
  have hK' : IsCompact K' := hK.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hS' : S' ⊆ K' := fun _ hz => hz.1
  have hn (x : E) (hx : x ∈ S) (i : Fin (k+1)) : t x i ≠ 0 ∧ u x i ≠ 0 :=
    ⟨(he x hx i).2.1 ▸ Complex.exp_ne_zero _, (he x hx i).1⟩
  have hP (z : Aug E) (hz : z ∈ K') : AnalyticAt ℂ (param p) z := by
    apply analyticAt_pi_iff.mpr
    intro i
    induction i using Fin.addCases with
    | left i => simpa only [param, Fin.append_left, Function.comp_apply] using
        analyticAt_pi_iff.mp ((hp _ hz.1).comp analyticAt_fst) i
    | right i => simpa only [param, Fin.append_right, Function.comp_apply] using
        analyticAt_pi_iff.mp (show AnalyticAt ℂ (fun z : Aug E => z.2.1) z from
          analyticAt_fst.comp analyticAt_snd) i
  have ho (f : E → Vec (k+1)) (hf : ∀ z ∈ K, AnalyticAt ℂ f z) (z : Aug E) (hz : z ∈ K') :
      AnalyticAt ℂ (omitRow i f) z :=
    analyticAt_pi_iff.mpr fun j => analyticAt_pi_iff.mp ((hf _ hz.1).comp analyticAt_fst) (i.succAbove j)
  have hr (z : Aug E) (hz : z ∈ K') : ∃ W : Set (Aug E), ZerosAt W z ∧
      (∀ᶠ y in 𝓝 z, y ∈ S' → y ∈ W) ∧
      (∀ᶠ y in 𝓝 z, y ∈ S' → Stationary W (v ∘ Prod.fst) (w ∘ Prod.fst)
        (param p) (omitRow i t) (omitRow i u) y) := by
    obtain ⟨W,hW,hsub,hr⟩ := hrank _ hz.1
    refine ⟨_,(hW.preimage analyticAt_fst rfl).inter (analytic_zeros c (ht _ hz.1) (hu _ hz.1)),?_,?_⟩
    · exact (continuous_fst.tendsto z).eventually hsub |>.mono fun y hy hs => ⟨hy hs.2.1,hs.2.2.2⟩
    filter_upwards [(continuous_fst.tendsto z).eventually hr] with y hy hs
    exact Stationary.augmented (hy hs.2.1) (ht _ hs.1.1) (hu _ hs.1.1) hs.2.2.1 (hn _ hs.2.1) hi
  obtain ⟨B,hB,hb⟩ := hc hK' hS' (fun _ hz => (hv _ hz.1).comp analyticAt_fst)
    (fun _ hz => (hw _ hz.1).comp analyticAt_fst) hP (ho t ht) (ho u hu) R
    (fun _ hz j => he _ hz.2.1 (i.succAbove j)) hr m
  refine ⟨B,hB,?_⟩
  intro H hH I x F hF hp hw hi hs
  rcases F.eq_empty_or_nonempty with rfl | ⟨i₀,hi₀⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (zero_le_one.trans hB) (pow_nonneg ((zero_le_one.trans hB).trans hH) _)
  obtain ⟨α,hα,ha,ha'⟩ := center (value c (u (x i₀)))
  let X i := (x i, α, value c (u (x i)) - α 0 / α 1)
  refine hb H hH X F ?_ ?_ hw hi
  · intro i hi
    have hx := hF i hi
    have hd : ‖value c (u (x i)) - α 0/α 1‖ ≤ D := by
      rw [ha']
      exact value_bound c he hx (hF i₀ hi₀) (hs i hi i₀ hi₀)
    refine ⟨⟨hS hx,mem_closedBall_zero_iff.mpr hα,mem_closedBall_zero_iff.mpr hd⟩,hx,ha,?_⟩
    apply (system_iff ha (fun i => (hn _ hx i).1) (fun i => (hn _ hx i).2)).mpr
    refine ⟨rfl,?_⟩
    unfold Equation
    rw [Complex.exp_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [Complex.exp_int_mul, (he _ hx i).2.1]
  intro i hi j hj
  exact congrArg (fun y => Fin.append y α) (hp i hi j hj)

end
end ZilberPink.Coordinates.HorizontalDimension.MultiLog
