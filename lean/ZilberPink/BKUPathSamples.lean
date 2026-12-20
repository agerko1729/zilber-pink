import ZilberPink.BKUPathPrincipal
import ZilberPink.ABODisplacement
import ZilberPink.AffineRationalMultiple

/-!
# A choice of markings for all separated arithmetic samples

The paths are chosen on the whole principal open before the
ultrafilter, scales, subvarieties and samples. No continuity
of this choice is asserted.
-/

namespace ZilberPink.Coordinates.AffinePrincipal

open Set Filter PunctureChain PrimeChart MvPolynomial Precision Separation
open scoped Topology
noncomputable section

variable {d r : ℕ} {p : Pol d} {hp : p ≠ 0}

private theorem least_budget (x : region p) : ∃ R : ℝ, 0 ≤ R ∧ Budget p x R ∧
    ∀ T : ℝ, 0 ≤ T → Budget p x T → R ≤ T := by
  let A := ‖x.val‖
  let B := ‖eval x.val p‖
  let R := max 0 (max (Real.log A) (-Real.log B))
  have hA : 0 ≤ A := norm_nonneg _
  have hB : 0 < B := norm_pos_iff.mpr x.property
  have hR : 0 ≤ R := le_max_left _ _
  have ha : Real.log A ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hb : -Real.log B ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨R,hR,⟨?_,?_⟩,fun T hT h => max_le hT (max_le ?_ ?_)⟩
  · change A ≤ Real.exp R
    rcases hA.eq_or_lt with he | he
    · rw [← he]; positivity
    exact (Real.log_le_iff_le_exp he).mp ha
  · change Real.exp (-R) ≤ B
    rw [← Real.exp_log hB,Real.exp_le_exp]
    linarith
  · rcases hA.eq_or_lt with he | he
    · rwa [← he,Real.log_zero]
    exact (Real.log_le_iff_le_exp he).mpr h.1
  · have hh : Real.exp (-T) ≤ B := h.2
    rw [← Real.exp_log hB,Real.exp_le_exp] at hh
    linarith

def PathChoice (z : (obj p hp).X) := ∀ x : (obj p hp).X, Path ((obj p hp).M.point x) ((obj p hp).M.point z)

def ControlledPaths (V : Variation (obj p hp).M r) {z : (obj p hp).X} (γ : PathChoice z) : Prop :=
  ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ x R, 0 ≤ R → Budget p (back p x).val R → ∀ i,
    (weilForm V.weight V.label (V.Q z) (V.transportedFrame (γ x)).val i i).re ≤ C*(1+R)^N

theorem exists_controlledPaths (V : Variation (obj p hp).M r) (z : (obj p hp).X) :
    ∃ γ : PathChoice z, ControlledPaths V γ := by
  obtain ⟨C,N,hC,h⟩ := metricPath_budget V z
  choose R hR hR' hleast using fun x : (obj p hp).X => least_budget (back p x)
  choose γ hγ using fun x => h x _ (hR x) (hR' x)
  refine ⟨γ,C,N,hC,fun x T hT ht i => (hγ x i).trans ?_⟩
  have := hR x
  have := hleast x T hT ht
  gcongr

theorem budget_of_separated (ha : ArithmeticProjection.Algebraic p) :
    ∃ k : ℕ, ∀ (Z : Subvariety (obj p hp).X) (x : (obj p hp).X) (R : ℝ),
      (obj p hp).M.SeparatedTests Z k R x → Budget p (back p x).val R := by
  let j : Fin d ↪ Fin (d+1) := ⟨Fin.succ, Fin.succ_injective _⟩
  let q := rename j p
  have hq := ((lowHeight_const tendsto_id ha).rename j).eventually_tests
  have hx := (lowHeight_X tendsto_id (0 : Fin (d+1))).eventually_tests
  obtain ⟨k,hq,hx⟩ := (hq.and hx).exists
  refine ⟨k,fun Z x R h => ?_⟩
  let M := (model p)
  have h₀ := nonzero p x
  have he : eval (M.chart 0 x) q = eval (back p x).val p := by
    rw [show q = rename j p from rfl,eval_rename]
    rfl
  have hn : q ∉ M.chartIdeal 0 (Z : Set (obj p hp).X) := by
    intro hq
    exact (back p x).property (he.symm.trans ((M.mem_chartIdeal _ _ _).mp hq x h.1 h₀))
  refine ⟨(pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr (fun i => h.chart_bound h₀ hx i.succ),?_⟩
  rw [← he]
  exact h.2 (0 : Fin (d+1)) h₀ q hq hn

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → (obj p hp).X}
    {Z : ℕ → Subvariety (obj p hp).X} {j : Fin (obj p hp).n}

/-- Low-equation separation and moderation in any one chart suffice. -/
theorem budget_of_baseSamples (ha : ArithmeticProjection.Algebraic p) (hu : Tendsto u (I : Filter ℕ) atTop)
    (h : (obj p hp).M.BaseSamples I u g j Z y)
    (hm : ∀ i, Moderate I u g (fun a => (obj p hp).M.chart j (y a) i)) :
    ∃ m : ℕ, ∀ᶠ a in (I : Filter ℕ), Budget p (back p (y a)).val ((u a:ℝ)^m) := by
  obtain ⟨k,hk⟩ := budget_of_separated (hp:=hp) ha
  obtain ⟨c,hc⟩ := exists_nat_gt g
  have h' : (obj p hp).M.BaseSamples I u c j Z y := by
    refine ⟨h.mem,fun q hq ht => h.test q hq ?_⟩
    obtain ⟨t,ht,he⟩ := ht
    exact ⟨t,hc.trans ht,he⟩
  have hm' : ∀ i, Moderate I u c (fun a => (obj p hp).M.chart j (y a) i) :=
    fun i t ht => hm i t (hc.trans ht)
  exact ⟨c+1,(h'.fixed_separation hu hm' k).mono fun _ h => hk _ _ _ h⟩

theorem ControlledPaths.diagonal {V : Variation (obj p hp).M r} {z : (obj p hp).X} {γ : PathChoice z}
    (hγ : ControlledPaths V γ) (ha : ArithmeticProjection.Algebraic p)
    (hu : Tendsto u (I : Filter ℕ) atTop) (h : (obj p hp).M.BaseSamples I u g j Z y)
    (hm : ∀ i, Moderate I u g (fun a => (obj p hp).M.chart j (y a) i)) :
    ∃ m : ℕ, ∀ᶠ a in (I : Filter ℕ), ∀ i,
      (weilForm V.weight V.label (V.Q z) (V.transportedFrame (γ (y a))).val i i).re ≤ (u a:ℝ)^m := by
  obtain ⟨C,N,hC,hb⟩ := hγ
  obtain ⟨k,hk⟩ := budget_of_baseSamples ha hu h hm
  obtain ⟨t,ht⟩ := exists_nat_gt (C*2^N)
  refine ⟨k*N+1,?_⟩
  filter_upwards [hk,hu.eventually (eventually_ge_atTop t),hu.eventually (eventually_ge_atTop 1)]
    with a ha hu hv i
  have he : C*2^N ≤ (u a:ℝ) := ht.le.trans (by exact_mod_cast hu)
  have hh : 1 ≤ (u a:ℝ)^k := one_le_pow₀ (by exact_mod_cast hv)
  calc
    _ ≤ C*(1+(u a:ℝ)^k)^N := hb (y a) _ (by positivity) ha i
    _ ≤ C*(2*(u a:ℝ)^k)^N := by gcongr; linarith
    _ = C*2^N*(u a:ℝ)^(k*N) := by rw [mul_pow,← pow_mul,mul_assoc]
    _ ≤ _ := by rw [pow_succ,mul_comm ((u a:ℝ)^(k*N))]; exact mul_le_mul_of_nonneg_right he (by positivity)

end
end ZilberPink.Coordinates.AffinePrincipal
