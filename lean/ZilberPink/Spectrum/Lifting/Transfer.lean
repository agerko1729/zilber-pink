import ZilberPink.Spectrum.Lifting.Coefficients
import ZilberPink.Spectrum.Lifting.Choice

/-!
# Traces of simultaneous block programs

In §A6 of OpenAI's *Adelic comparison for tensors and Hodge filtrations*,
the finite places use the full trace and the infinite places omit the
distinguished lift. Only the scalar coefficients change when taking
these sums, since the block responses are over the ground field.
-/

namespace ZilberPink.Spectrum.Lift
open NumberField TraceCover
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K L : Type*}
  [Field K] [Field L] [Algebra K L]

private theorem shared_sim {α : Type*} [Fintype α] {D Y : Raw ι K} {n : ℕ}
    {s : List (List (Fin n))} {d : ℕ} {F : Finset (𝓞 K)} {r b : ℝ} (hb : 0 ≤ b)
    {z : α → (D.power n).Index → L} (hs : ∀ i, Sim D Y s d F r b (z i)) :
    ∃ (t : ℕ) (c : α → Fin t → L) (H : Fin t → Raw.Maps D Y n),
      (t:ℝ) ≤ Fintype.card α * r ∧ (∀ i j (v : L →+* ℂ), ‖v (c i j)‖ ≤ b) ∧
      (∀ j, Raw.Factors s d F (H j)) ∧
      ∀ i x, z i x = ∑ j, c i j * algebraMap K L (Raw.response (H j) x) := by
  classical
  choose t a H h₁ h₂ h₃ he using hs
  let I := Σ i, Fin (t i)
  let e := (Fintype.equivFin I).symm
  let c i (j : I) := if j.1 = i then a j.1 j.2 else 0
  refine ⟨Fintype.card I, fun i j => c i (e j), fun j => H (e j).1 (e j).2, ?_, ?_,
    fun j => h₃ _ _, fun i x => ?_⟩
  · simpa [I] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h₁ i)
  · intro i j v
    dsimp only [c]
    split
    · exact h₂ _ _ _
    simpa using hb
  rw [e.sum_comp (fun l : I => c i l * algebraMap K L (Raw.response (H l.1 l.2) x))]
  simp [I, Fintype.sum_sigma, c, he]

variable (L) [NumberField K] [NumberField L] [IsTotallyComplex K]

/-- The total number of maps is bounded by the sum of the local term
budgets. The relative degree affects only the uniform dyadic exponent. -/
theorem sim_trace (D Y : Raw ι K) (hY : ∀ x, ∃ y : 𝓞 K, Y.val x = (y:K))
    (F : Finset (𝓞 K)) (S : Finset (FinitePlace K)) (a b h : ℕ) :
    ∃ E : ℕ, ∀ {n : ℕ}, 0 < n → ∀ (s : List (List (Fin n))) (d : ℕ) (r : ℝ)
      (z : InfinitePlace K ⊕ ↥S → (D.power n).Index → L),
      (∀ v, Sim D Y s d F r (2^(a*n)) (z v)) →
      Fintype.card (InfinitePlace K ⊕ ↥S) * r ≤ 2^(b*n) →
      ∀ (U P : (D.power n).Index → K),
      (∀ x, (∀ w : S, w.val (U x - Algebra.trace K L (z (.inr w) x)) ≤ w.val (2:K)^((h+1)*n)) ∧
        (∀ w : FinitePlace K, w ∉ S → w (U x) ≤ w (2:K)^((h+1)*n))) →
      (∀ (v : InfinitePlace K) x, ‖v.embedding (U x - P x) -
        ∑ i ∈ Finset.univ.erase (first K L), lift L v i (z (.inl v) x)‖ ≤ ((2:ℝ)^((h+1)*n))⁻¹) →
      ∃ (t : ℕ) (k : Fin t → K) (H : Fin t → Raw.Maps D Y n),
        (t:ℝ) ≤ Fintype.card (InfinitePlace K ⊕ ↥S) * r ∧ (∀ j, Raw.DyadicBound E n (k j)) ∧
        (∀ j, Raw.Factors s d F (H j)) ∧ ∀ x, Raw.Accurate h n (P x - Raw.output k H x) := by
  classical
  let J := Finset.univ.erase (first K L)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (J.card:ℝ) (show (1:ℝ) < 2 by norm_num)
  obtain ⟨E, hE⟩ := Raw.trace_assemble D Y hY F S (m+a) b h
  refine ⟨E, fun {n} hn s d r z hz hr U P hf he => ?_⟩
  obtain ⟨t, c, H, ht, hc, hH, hout⟩ := shared_sim (by positivity) hz
  let f (w : S) j := Algebra.trace K L (c (.inr w) j)
  let q (v : InfinitePlace K) j := ∑ i ∈ J, lift L v i (c (.inl v) j)
  have hfin (w : S) x : Algebra.trace K L (z (.inr w) x) = Raw.output (f w) H x := by
    rw [hout, map_sum, Raw.output]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have hinf (v : InfinitePlace K) x : (∑ i ∈ J, lift L v i (z (.inl v) x)) =
      ∑ j, q v j * v.embedding (Raw.response (H j) x) := by
    simp only [hout, map_sum, map_mul, lift_algebraMap, q, Finset.sum_mul]
    exact Finset.sum_comm
  have hq v j : ‖q v j‖ ≤ (2:ℝ)^((m+a)*n) := by
    calc
      _ ≤ ∑ _ ∈ J, (2:ℝ)^(a*n) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hc _ _ _)
      _ ≤ (2:ℝ)^(m*n) * 2^(a*n) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (hm.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right m hn))) (by positivity)
      _ = _ := by rw [add_mul, pow_add]
  obtain ⟨k, hk, hacc⟩ := hE hn (ht.trans hr) H (fun j => ⟨s, d, hH j⟩) U P f q
    (by simpa only [hfin] using hf) hq (by simpa only [← hinf] using he)
  exact ⟨t, k, H, ht, hk, hH, hacc⟩

end
end ZilberPink.Spectrum.Lift

/-!
## From a simultaneous lift to a blocked comparison

The finite-place errors control the trace of the whole program.
At infinity the first copy recovers the original program and only
the other copies of the selected inputs have to be simulated.
This is the last trace step in §A6 of OpenAI, *Adelic comparison
for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Lift
open NumberField TraceCover Module
noncomputable section
universe u
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
  {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (φ : ι → τ) (D Y : Raw ι K) (R : Raw τ K)
  (S : Finset (FinitePlace K)) (V : InfinitePlace K ⊕ ↥S → ∀ n, (R.power n).Index → K)

def Small (h : ℕ) (W : ℝ) (n : ℕ) : Prop :=
  (∀ w : InfinitePlace K, ∑ y, ‖w.embedding ((R.power n).val y - V (.inl w) n y)‖^2 ≤
    Real.exp (-(2*((h:ℝ)+10)+W+3)*n)) ∧
  (∀ (w : S) y, w.val ((R.power n).val y - V (.inr w) n y) ≤ w.val (2:K)^((h+2)*n)) ∧
  (∀ w : FinitePlace K, w ∉ S → ∀ y, w ((R.power n).val y) ≤ w (2:K)^((h+2)*n))

variable (L)

theorem trace_program [IsTotallyComplex K]
    (hY : ∀ x, ∃ y : 𝓞 K, Y.val x = (y:K)) (h a b : ℕ) (F : Finset (𝓞 K)) :
    ∃ E : ℕ, ∀ {n r : ℕ} (W rate : ℝ) (s : List (List (Fin n))) (d : ℕ),
      0 < n → (r:ℝ) ≤ Real.exp n → (finrank K L:ℝ) ≤ Real.exp n →
      Fintype.card (InfinitePlace K ⊕ ↥S) * (r * rate) ≤ 2^(b*n) →
      Small R S V h W n →
      ∀ (q : Fin r → (D.power n).Index → K)
        (Q : Fin r → ((R.power n).Index → K) → (D.power n).Index → L),
      (∀ j x, IntegralForm (fun v => Q j v x)) →
      (∀ j (v : InfinitePlace K) x, ‖lift L v (first K L) (Q j (R.power n).val x) -
        v.embedding (q j x)‖ ≤ Real.exp (-((h:ℝ)+10)*n)) →
      (∀ j v i, i ≠ first K L → ∀ x, ‖lift L v i (Q j (R.power n).val x - Q j (V (.inl v) n) x)‖ ≤
        Real.exp ((3-((h:ℝ)+10))*n)) →
      (∀ j w, Sim D Y s d F rate (2^(a*n)) (Q j (V w n))) →
      (∀ x, Raw.Accurate (h+1) n ((D.power n).val x - ∑ j, q j x)) →
      ∃ (t : ℕ) (k : Fin t → K) (M : Fin t → Raw.Maps D Y n),
        (t:ℝ) ≤ Fintype.card (InfinitePlace K ⊕ ↥S) * (r * rate) ∧
        (∀ i, Raw.DyadicBound E n (k i)) ∧ (∀ i, Raw.Factors s d F (M i)) ∧
        ∀ x, Raw.Accurate h n ((D.power n).val x - Raw.output k M x) := by
  obtain ⟨E, hE⟩ := sim_trace L D Y hY F S a b (h+1)
  refine ⟨E, fun {n r} W rate s d hn hr hl hb hV q Q hi hf ho hs he => ?_⟩
  let f x (v : (R.power n).Index → K) := Algebra.trace K L (∑ j, Q j v x)
  let z w x := ∑ j, Q j (V w n) x
  have hz w : Sim D Y s d F (r * rate) (2^(a*n)) (z w) := by
    simpa only [Fintype.card_fin] using Sim.sum _ (fun j => hs j w)
  have ht x : IntegralForm (f x) := (IntegralForm.sum (fun j => hi j x)).trace
  have hfin x : (∀ w : S, w.val (f x (R.power n).val - Algebra.trace K L (z (.inr w) x)) ≤
      w.val (2:K)^((h+2)*n)) ∧ (∀ w : FinitePlace K, w ∉ S →
        w (f x (R.power n).val) ≤ w (2:K)^((h+2)*n)) := by
    constructor
    · intro w
      change w.val (f x _ - f x _) ≤ _
      rw [(ht x).sub]
      exact (ht x).bound w.val (by positivity) (hV.2.1 w)
    exact fun w hw => (ht x).bound w (by positivity) (hV.2.2 w hw)
  obtain ⟨t,k,M,hc,hk,hM,hacc⟩ := hE hn s d _ z hz hb (fun x => f x (R.power n).val)
    (fun x => ∑ j, q j x) hfin (fun w x => trace_error w h hn hr hl _ _ _
      (fun j => hf j w x) (fun j i hij => ho j w i hij x))
  exact ⟨t,k,M,hc,hk,hM,fun x => by simpa only [sub_add_sub_cancel] using Raw.Accurate.add hn (he x) (hacc x)⟩

end
end ZilberPink.Spectrum.Lift

/-!
## Transferring a blocked comparison at a prescribed precision

The extension and then the enlarged chunk length may depend on
the seed bound and the maps of the first test. Neither depends
on n, the seed partition, or the actual summand.
-/

namespace ZilberPink.Spectrum.Lift
open NumberField TraceCover Module
noncomputable section
universe u
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
  {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K]
  (φ : ι → τ) (D Y : Raw ι K) (R : Raw τ K)
  (S : Finset (FinitePlace K)) (V : InfinitePlace K ⊕ ↥S → ∀ n, (R.power n).Index → K)

private theorem budgets {u : ℝ} (hu : 1 < u) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ (n : ℕ) (a b : ℝ), 0 ≤ b → a ≤ Real.exp (ε*n) →
      b ≤ Real.exp (ε*n) → a * (b * Real.exp (ε*n)) ≤ u^n ∧ a * (b * Real.exp (ε*n)) ≤ 2^n := by
  let v := min u 2
  have hv : 1 < v := lt_min hu (by norm_num)
  let ε := min 1 (Real.log v / 3)
  refine ⟨ε, lt_min zero_lt_one (div_pos (Real.log_pos hv) (by norm_num)), min_le_left _ _,
    fun n a b hb ha hc => ?_⟩
  have he : 3*ε ≤ Real.log v := by linarith only [min_le_right 1 (Real.log v / 3)]
  have hp : a * (b * Real.exp (ε*n)) ≤ v^n := calc
    _ ≤ Real.exp (ε*n) * (Real.exp (ε*n) * Real.exp (ε*n)) :=
      mul_le_mul ha (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity) (by positivity)
    _ = Real.exp ((n:ℝ)*(3*ε)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp ((n:ℝ)*Real.log v) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
    _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans hv)]
  exact ⟨hp.trans (pow_le_pow_left₀ (zero_lt_one.trans hv).le (min_le_left _ _) _),
    hp.trans (pow_le_pow_left₀ (zero_lt_one.trans hv).le (min_le_right _ _) _)⟩

/-- The arithmetic lifting and trace of §A6. The size of the full
input and the initial maps never appear in the residual hypothesis. -/
theorem transfer (hY : ∀ x, ∃ y : 𝓞 K, Y.val x = (y:K))
    (hR : (Raw.merge φ D).Blocked R) (h : ℕ) {W : ℝ} (hD : (Fintype.card D.Index:ℝ) ≤ Real.exp W)
    (hLow : ∀ n, Small R S V h W n)
    (hHigh : ∀ (L : Type u) [Field L] [NumberField L] [Algebra K L], High L φ D Y R V)
    {u : ℝ} (hu : 1 < u) (p : ℕ) : D.BlockedAt Y u h p := by
  classical
  obtain ⟨ε,hε,hε',hbd⟩ := budgets hu
  have hv := Real.one_lt_exp_iff.mpr hε
  obtain ⟨d,e,N,F,hF⟩ := hR (Real.exp ε) hv (h+1) p
  obtain ⟨L,_,_,_,a,t,N',G,hG⟩ := lift_program φ D Y R S V hHigh d e F (H := (h:ℝ)+10) hε hD
  obtain ⟨E,hE⟩ := trace_program L D Y R S V hY h a 1 G
  let m := Fintype.card (InfinitePlace K ⊕ ↥S)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (m:ℝ) hv
  refine ⟨t,E,N+N'+k+finrank K L+1,G,fun n hn s hs hp => ?_⟩
  obtain ⟨r,α,M,hr,hα,hM,hout⟩ := hF n (by omega) s hs hp
  choose Q hi hf ho hsim using fun j => hG n (by omega) (hLow n).1 s (M j) (α j) (hM j) (hα j)
  have he : Real.exp ε ^ n = Real.exp (ε*n) := by rw [mul_comm, Real.exp_nat_mul]
  rw [he] at hr
  have hm : (m:ℝ) ≤ Real.exp (ε*n) :=
    hk.le.trans ((pow_le_pow_right₀ hv.le (show k ≤ n by omega)).trans_eq he)
  obtain ⟨hu',hb⟩ := hbd n m r (Nat.cast_nonneg _) hm hr
  have hr' : (r:ℝ) ≤ Real.exp n :=
    hr.trans (Real.exp_le_exp.mpr (mul_le_of_le_one_left (Nat.cast_nonneg _) hε'))
  have hl : (finrank K L:ℝ) ≤ Real.exp n :=
    (Nat.cast_le.mpr (show finrank K L ≤ n by omega)).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  let q j x := α j * Raw.response (M j) (pad φ D x)
  obtain ⟨r',a',M',hc,hb',hm',he'⟩ := hE W (Real.exp (ε*n)) s t (by omega) hr' hl
    (by simpa only [one_mul] using hb) (hLow n) q Q hi hf ho hsim (fun x => hout (pad φ D x))
  exact ⟨r',a',M',hc.trans hu',hb',hm',he'⟩

end
end ZilberPink.Spectrum.Lift
