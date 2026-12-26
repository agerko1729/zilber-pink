import ZilberPink.Spectrum.Parity.Height
import ZilberPink.Spectrum.Local.Alphabets
import Mathlib.MeasureTheory.Measure.Support

/-!
# A single distribution with shared-label bonuses

In §A8 of OpenAI's *Adelic comparison for tensors and Hodge
filtrations*, every certified binary label contributes to the
height bound. A tensor can admit different certificates. Keep
the count as a separate parameter in the finite tests so their
bonuses add when the certificates are multiplied.
-/

namespace ZilberPink.Spectrum.Parity
open Tensor Local MeasureTheory
noncomputable section
variable {J : Type} [Fintype J] [DecidableEq J] [Nontrivial J]
    {K : Type*} [Field K] [NumberField K] [Scaling K]
    (P : Tensor J K →+* ℝ) (q : ℝ)

abbrev LabelSamples := Samples (costsAt P Scaled.placesNorm q)

def LabelLaw [MeasurableSpace (LabelSamples P q)] (μ : ProbabilityMeasure (LabelSamples P q)) : Prop :=
  ∀ (X : Regular J K) (k : ℕ), Carries X.val k → ∀ s : Finset (Places K),
    (∀ v ∉ s, (Scaled.placesNorm v).norm X.val ≤ 1) →
    q * (k * Real.log 2 / 2) ≤ ∫ ψ, ∑ v ∈ s,
      Scaled.weight v * (Real.log ((ψ v).value X) - geometric P q X)
      ∂(μ : Measure (LabelSamples P q))

variable {q}

/-- The law works for all label counts, including zero, and
every finite set satisfying the omitted-place norm bound. -/
theorem label_distribution (hP : MonotoneMap (· ≤ ·) P) (hq : 0 < q) (hq' : q < 1)
    (h : ∀ (X : Regular J K) (k : ℕ), Carries X.val k → ∀ s : Finset (Places K),
      (∀ v ∉ s, (Scaled.placesNorm v).norm X.val ≤ 1) →
      HeightExclusion P Scaled.placesNorm Scaled.weight X s (k * Real.log 2 / 2)) :
    letI := borel (LabelSamples P q)
    ∃ μ : ProbabilityMeasure (LabelSamples P q), LabelLaw P q μ := by
  classical
  borelize (LabelSamples P q)
  let R := costsAt P Scaled.placesNorm q
  let S := {i : Local.Test (Places K) J K |
    (∃ k, Carries i.array.val k ∧ i.bonus = q * (k * Real.log 2 / 2)) ∧
    ∀ v ∉ i.places, (Scaled.placesNorm v).norm i.array.val ≤ 1}
  have hj (i) (hi : i ∈ S) (j) (hj : j ∈ S) : i.join j ∈ S := by
    obtain ⟨k,hk,he⟩ := hi.1
    obtain ⟨l,hl,he'⟩ := hj.1
    refine ⟨⟨k+l,hk.times hl,?_⟩, fun v hv => ?_⟩
    · simp only [Local.Test.join, he, he', Nat.cast_add]
      ring
    simp only [Local.Test.join, Finset.mem_union, not_or] at hv
    change (Scaled.placesNorm v).norm (i.array.val.times j.array.val) ≤ 1
    rw [LocalNorm.times]
    exact mul_le_one₀ (hi.2 v hv.1) ((Scaled.placesNorm v).nonneg _) (hj.2 v hv.2)
  have ho (i) (hi : i ∈ S) : i.omitted R (geometric P q) := by
    intro v hv
    apply (rate_upper P Scaled.placesNorm hP hq hq' v i.array).trans
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hq.le
      (Real.log_nonpos ((Scaled.placesNorm v).nonneg _) (hi.2 v hv)))
  have hp (i) (hi : i ∈ S) : 0 ≤ i.threshold R Scaled.weight (geometric P q) := by
    obtain ⟨k,hk,he⟩ := hi.1
    rw [Local.Test.threshold, he, sub_nonneg, mul_comm q]
    exact partial_sum P Scaled.placesNorm Scaled.weight hP hq hq' _ _ (h _ k hk _ hi.2)
  have hv (v : Places K) : ValidCost (R v) := valid_weighted P hP (Scaled.placesNorm v) hq hq'.le
  obtain ⟨μ,hμ⟩ := simultaneous (R := R) hv (fun v => (Scaled.weight_pos v).le)
    (geometric_add P hP q) S hj ho hp
  refine ⟨μ,fun X k hk s hout => ?_⟩
  letI (v : Places K) : CompactSpace (Character (R v)) := Character.compact (hv v)
  let i : Local.Test (Places K) J K := ⟨s,X,q * (k * Real.log 2 / 2)⟩
  have hz := hμ i ⟨⟨k,hk,rfl⟩,hout⟩
  have hc := i.continuous Scaled.weight (geometric P q) hv
  have hm := hc.integrable_of_hasCompactSupport (μ := (μ : Measure _))
    (HasCompactSupport.of_compactSpace _)
  have hh (ψ : LabelSamples P q) : ∑ v ∈ s, Scaled.weight v * (Real.log ((ψ v).value X) - geometric P q X) =
      i.margin R Scaled.weight (geometric P q) ψ + q * (k * Real.log 2 / 2) := (sub_add_cancel _ _).symm
  simp_rw [hh]
  rw [integral_add hm (integrable_const _), integral_const, probReal_univ, one_smul]
  exact le_add_of_nonneg_left hz

end
end ZilberPink.Spectrum.Parity

/-!
## Almost sure equality for binary shared labels

For a single shared label the norm costs already attain the
lower bound in the product inequality from §A8 of OpenAI's
*Adelic comparison for tensors and Hodge filtrations*. No
place in a finite sum can therefore have a strict shortfall
on a set of positive measure. Countability gives one set
of full measure for all places and all nonempty supports.
-/

namespace ZilberPink.Spectrum.Parity
open Tensor Local MeasureTheory
open private Scaffold.diagonal_const Scaffold.diagonal_binary Scaffold.diagonal_arch
  Scaffold.price_label from ZilberPink.Spectrum.Square.Scaffold
noncomputable section
variable {J : Type} [Fintype J] [DecidableEq J]
    {K : Type*} [Field K] [NumberField K] [Scaling K] {S : Finset J}

private def sharedBit (hS : S.Nonempty) : Regular J K := ⟨Scaffold.label K 2 S, by
  haveI := hS.coe_sort
  exact ⟨fun _ _ => (0:Fin 2), (Scaffold.diagonal_const K 2 (σ:=↥S) 0).trans_ne one_ne_zero⟩⟩

theorem bit_finite_norm (hS : S.Nonempty) (v : NumberField.FinitePlace K) :
    (Scaled.placesNorm (.inr v)).norm (Scaffold.label K 2 S) = 1 := by
  haveI := hS.coe_sort
  let a := Scaled.finiteAbs v
  let D : Raw ↥S K := Raw.diagonal 2
  rw [Scaled.placesNorm,Scaffold.label,LocalNorm.maximum_merge]
  change (LocalNorm.maximum a).norm D = 1
  refine le_antisymm (LocalNorm.maximum_le a D zero_le_one (fun x => ?_)) ?_
  · rcases Scaffold.diagonal_binary K 2 x with h | h <;> simp [D,h]
  have h : D.val (fun _ => (0:Fin 2)) = 1 := Scaffold.diagonal_const K 2 _
  simpa only [h,map_one] using (LocalNorm.maximum a).entry_le D (fun _ => (0:Fin 2))

theorem bit_infinite_norm (hS : S.Nonempty) (v : NumberField.InfinitePlace K) :
    (Scaled.placesNorm (.inl v)).norm (Scaffold.label K 2 S) = Real.sqrt 2 := by
  haveI := hS.coe_sort
  rw [Scaled.placesNorm,Scaffold.label,LocalNorm.archimedean_merge,Scaffold.diagonal_arch,Nat.cast_ofNat]

variable (P : Tensor J K →+* ℝ) (hP : MonotoneMap (· ≤ ·) P) (q : ℝ)
include hP

/-- The archimedean part adds half the local norm exponent
to the geometric exponent of a binary label. -/
theorem bit_cost_log (hS : S.Nonempty) (v : Places K) :
    Real.log (cost P (Scaled.placesNorm v) q (Scaffold.label K 2 S)) =
      (1-q) * (width P S * Real.log 2) + overhead v (q*Real.log 2/2) := by
  obtain ⟨hp,hw⟩ := Scaffold.price_label K 2 S (by decide) hS P hP
  have hn : 0 < (Scaled.placesNorm v).norm (Scaffold.label K 2 S) :=
    ((Scaled.placesNorm v).pos _).mpr (sharedBit (K:=K) hS).property
  rw [cost, Real.log_mul (Real.rpow_pos_of_pos hp _).ne' (Real.rpow_pos_of_pos hn _).ne',
    Real.log_rpow hp, hw, Nat.cast_ofNat, Real.log_rpow hn]
  cases v with
  | inl v =>
    rw [bit_infinite_norm hS v,Real.log_sqrt (by norm_num),overhead]
    ring
  | inr v => rw [bit_finite_norm hS v,Real.log_one,mul_zero,overhead]

private theorem total_bit (hS : S.Nonempty) (s : Finset (Places K)) (hs : atInfinity K ⊆ s) :
    ∑ v ∈ s, Scaled.weight v * (Real.log (cost P (Scaled.placesNorm v) q (Scaffold.label K 2 S)) -
      geometric P q (sharedBit hS)) = q * (Real.log 2/2) := by
  have he : geometric P q (sharedBit hS) = (1-q) * (width P S * Real.log 2) := by
    unfold geometric sharedBit
    rw [(Scaffold.price_label K 2 S (by decide) hS P hP).2, Nat.cast_ofNat]
  simp_rw [he,bit_cost_log P hP q hS,add_sub_cancel_left]
  rw [← Finset.sum_subset hs]
  · trans ∑ v ∈ atInfinity K, Scaled.weight v * (q * Real.log 2/2)
    · refine Finset.sum_congr rfl fun v hv => ?_
      cases v with
      | inl _ => rfl
      | inr v => exact (inr_not_mem_atInfinity v hv).elim
    rw [← Finset.sum_mul,Scaled.sum_weight_atInfinity,one_mul,mul_div_assoc]
  intro v _ hv
  cases v with
  | inl v => exact (hv (inl_mem_atInfinity v)).elim
  | inr _ => exact mul_zero _

variable [Nontrivial J] {P q} (hq : 0 < q) (hq' : q < 1)
    [MeasurableSpace (LabelSamples P q)] [BorelSpace (LabelSamples P q)]
    {μ : ProbabilityMeasure (LabelSamples P q)}
include hq hq'

private theorem bit_sharp (hμ : LabelLaw P q μ) (hS : S.Nonempty)
    (s : Finset (Places K)) (hs : atInfinity K ⊆ s) :
    ∀ᵐ ψ ∂(μ : Measure (LabelSamples P q)), ∀ v ∈ s,
      (ψ v).eval (Scaffold.label K 2 S) = cost P (Scaled.placesNorm v) q (Scaffold.label K 2 S) := by
  let X := sharedBit (K:=K) hS
  have hout (v : Places K) (hv : v ∉ s) : (Scaled.placesNorm v).norm X.val ≤ 1 := by
    cases v with
    | inl v => exact (hv (hs (inl_mem_atInfinity v))).elim
    | inr v => exact (bit_finite_norm hS v).le
  have hl := hμ X 1 (.bit S hS) s hout
  simp only [Nat.cast_one, one_mul] at hl
  let R := costsAt P Scaled.placesNorm q
  have hR (v) : ValidCost (R v) := valid_weighted P hP (Scaled.placesNorm v) hq hq'.le
  haveI (v : Places K) : CompactSpace (Character (costsAt P Scaled.placesNorm q v)) := Character.compact (hR v)
  let U (v : Places K) := cost P (Scaled.placesNorm v) q (Scaffold.label K 2 S)
  let f (ψ : LabelSamples P q) (v : Places K) := Scaled.weight v * (Real.log ((ψ v).value X) - geometric P q X)
  let b (v : Places K) := Scaled.weight v * (Real.log (U v) - geometric P q X)
  have hu (ψ : LabelSamples P q) (v : Places K) : (ψ v).value X ≤ U v := by
    rw [← (ψ v).applies X]
    exact ((ψ v).bounds (hR v) X.val).2.trans (r_le _ (cost_nonneg P hP _ _))
  have hf (ψ : LabelSamples P q) (v : Places K) : f ψ v ≤ b v :=
    mul_le_mul_of_nonneg_left
      (sub_le_sub_right (Real.log_le_log ((ψ v).positive (hR v) X) (hu ψ v)) _) (Scaled.weight_pos v).le
  have hb : ∑ v ∈ s, b v = q * (Real.log 2/2) := total_bit P hP q hS s hs
  let F := fun ψ : LabelSamples P q => ∑ v ∈ s, f ψ v
  let B := fun _ : LabelSamples P q => ∑ v ∈ s, b v
  have hc : Continuous F := by
    refine continuous_finsetSum _ fun v _ => continuous_const.mul (Continuous.sub ?_ continuous_const)
    exact ((Character.continuous_value X).comp (continuous_apply v)).log
      (fun ψ => ((ψ v).positive (hR v) X).ne')
  have hi := hc.integrable_of_hasCompactSupport (μ := (μ : Measure _)) (HasCompactSupport.of_compactSpace _)
  have hj : Integrable B (μ : Measure _) := integrable_const _
  have ht : F ≤ᵐ[(μ : Measure _)] B := Filter.Eventually.of_forall fun ψ =>
    Finset.sum_le_sum fun v _ => hf ψ v
  have hz : F =ᵐ[(μ : Measure _)] B := by
    apply (integral_eq_iff_of_ae_le hi hj ht).mp
    refine le_antisymm (integral_mono_ae hi hj ht) ?_
    unfold B
    rw [integral_const,probReal_univ,one_smul,hb]
    exact hl
  filter_upwards [hz] with ψ hψ
  intro v hv
  change (ψ v).eval X.val = U v
  rw [(ψ v).applies X]
  apply le_antisymm (hu ψ v)
  by_contra! he
  have hlt : f ψ v < b v := mul_lt_mul_of_pos_left
    (sub_lt_sub_right (Real.strictMonoOn_log ((ψ v).positive (hR v) X)
      (((ψ v).positive (hR v) X).trans he) he) _) (Scaled.weight_pos v)
  exact (Finset.sum_lt_sum (fun w _ => hf ψ w) ⟨v,hv,hlt⟩).ne hψ

/-- A single full-measure set gives exact costs for every
binary shared label at every place. -/
theorem LabelLaw.sharp (hμ : LabelLaw P q μ) :
    ∀ᵐ ψ ∂(μ : Measure (LabelSamples P q)), ∀ (v : Places K) (S : Finset J), S.Nonempty →
      (ψ v).eval (Scaffold.label K 2 S) = cost P (Scaled.placesNorm v) q (Scaffold.label K 2 S) := by
  classical
  haveI := countable_places K
  refine ae_all_iff.mpr fun v => ae_all_iff.mpr fun S => ?_
  by_cases hS : S.Nonempty
  · filter_upwards [bit_sharp hP hq hq' hμ hS (insert v (atInfinity K)) (Finset.subset_insert _ _)] with ψ h _
    exact h v (Finset.mem_insert_self _ _)
  exact Filter.Eventually.of_forall fun _ h => (hS h).elim

end
end ZilberPink.Spectrum.Parity

/-!
## Sharp shared-label prices on a minimal plane

The probability law is chosen once at a fixed list of positions
and exponent. Its product bounds hold in expectation. Its
shared-label formulas hold on one common set of full measure.
-/

namespace ZilberPink.Spectrum.Parity
open Tensor Local MeasureTheory
noncomputable section
variable {J : Type} [Fintype J] [DecidableEq J] [Nontrivial J]
  {K : Type*} [Field K] [NumberField K] [Scaling K]
  (P : Tensor J K →+* ℝ) (hP : MonotoneMap (· ≤ ·) P) (q : ℝ)
  (v : Places K) (S : Finset J)

def exponent := (1-q) * width P S + overhead v (q/2)

omit [Scaling K] in
include hP in
theorem exponent_nonneg (hq : 0 ≤ q) (hq' : q ≤ 1) : 0 ≤ exponent P q v S := by
  refine add_nonneg (mul_nonneg (sub_nonneg.mpr hq') (width_nonneg P hP S)) ?_
  cases v <;> simp only [overhead] <;> positivity

include hP in
theorem cost_binary (hS : S.Nonempty) :
    cost P (Scaled.placesNorm v) q (Scaffold.label K 2 S) = (2:ℝ)^exponent P q v S := by
  have hn : 0 < (Scaled.placesNorm v).norm (Scaffold.label K 2 S) := by
    cases v with
    | inl v => rw [bit_infinite_norm hS v]; positivity
    | inr v => rw [bit_finite_norm hS v]; exact zero_lt_one
  have hX := (nonzero_iff _).mpr (((Scaled.placesNorm v).pos _).mp hn)
  have ht : 1 ≤ P (ofRaw (Scaffold.label K 2 S)) := by simpa using hP _ _ (bounded.one hX)
  have hc : 0 < cost P (Scaled.placesNorm v) q (Scaffold.label K 2 S) :=
    mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) _) (Real.rpow_pos_of_pos hn _)
  apply Real.log_injOn_pos hc (Real.rpow_pos_of_pos two_pos _)
  rw [Real.log_rpow two_pos, bit_cost_log P hP q hS v, exponent]
  cases v <;> unfold overhead <;> ring

def SharpLabels (ψ : LabelSamples P q) : Prop :=
  ∀ (v : Places K) (S : Finset J), S.Nonempty → ∀ d : ℕ, 0 < d →
    (ψ v).eval (Scaffold.label K d S) = (d:ℝ)^exponent P q v S

include hP in
theorem LabelLaw.alphabets (hq : 0 < q) (hq' : q < 1)
    [MeasurableSpace (LabelSamples P q)] [BorelSpace (LabelSamples P q)]
    {μ : ProbabilityMeasure (LabelSamples P q)} (hμ : LabelLaw P q μ) :
    ∀ᵐ ψ ∂(μ : Measure (LabelSamples P q)), SharpLabels P q ψ := by
  filter_upwards [hμ.sharp hP hq hq'] with ψ h
  intro v S hS d hd
  exact label_of_two P hP hq hq'.le v (ψ v) S hS (exponent_nonneg P hP q v S hq.le hq'.le)
    ((h v S hS).trans (cost_binary P hP q v S hS)) d hd


include hP in
/-- The direct sum is formed only at the indicated legs. At
exponent zero the operation is maximum, including zero arrays. -/
theorem SharpLabels.direct (hq : 0 < q) (hq' : q ≤ 1)
    {ψ : LabelSamples P q} (h : SharpLabels P q ψ) (hs : S.Nonempty)
    (A B : Raw ↥S K) :
    let u := exponent P q v S
    let Ψ := fun T : Raw ↥S K => (ψ v).eval (Raw.merge Subtype.val T)
    if u = 0 then Ψ (A.plus B) = max (Ψ A) (Ψ B)
    else Ψ (A.plus B)^u⁻¹ = Ψ A^u⁻¹ + Ψ B^u⁻¹ := by
  have he := h v S hs 2 (by decide)
  norm_num only [Nat.cast_ofNat] at he
  dsimp only
  split_ifs with hz
  · rw [hz, Real.rpow_zero] at he
    exact direct_max_on P hP hq hq' v (ψ v) S hs he A B
  have hu := lt_of_le_of_ne (exponent_nonneg P hP q v S hq.le hq') (Ne.symm hz)
  exact direct_on P hP hq hq' v (ψ v) S hs hu he A B

variable [NumberField.IsTotallyComplex K] {W : Config ℂ → ℝ}
    (F : ModularFamily K W) (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
    (hm : F.IsMinimal) (x : J → ℂ)
include hw hd hm

/-- One law works for all tensors, label counts, eligible place
sets, shared-label supports and positive alphabet sizes. -/
theorem minimal_prices (hp : 0 < W (Config.of x)) {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    let P := F.eval (Config.of x)
    letI := borel (LabelSamples P q)
    ∃ μ : ProbabilityMeasure (LabelSamples P q), LabelLaw P q μ ∧
      ∀ᵐ ψ ∂(μ : Measure (LabelSamples P q)), SharpLabels P q ψ := by
  let P := F.eval (Config.of x)
  borelize (LabelSamples P q)
  have hP : MonotoneMap (· ≤ ·) P := fun _ _ h => F.mono _ _ _ (OrderKind.modular.of_le h)
  obtain ⟨μ,hμ⟩ := label_distribution P hP hq hq' (fun X k hc s hs =>
    label_height F hw hd hm x X k hc s hs hp)
  exact ⟨μ,hμ,hμ.alphabets P hP q hq hq'⟩

end
end ZilberPink.Spectrum.Parity

/-! The sharp equalities extend to the entire support by continuity. -/

namespace ZilberPink.Spectrum.Parity
open Tensor Local MeasureTheory
noncomputable section
variable {J : Type} [Fintype J] [DecidableEq J] [Nontrivial J]
  {K : Type*} [Field K] [NumberField K] [Scaling K]
  (P : Tensor J K →+* ℝ) (q : ℝ)

omit [Nontrivial J] in
theorem closed_sharp : IsClosed {ψ | SharpLabels P q ψ} := by
  unfold SharpLabels
  simp_rw [Set.setOf_forall]
  exact isClosed_iInter fun v => isClosed_iInter fun S => isClosed_iInter fun _ =>
    isClosed_iInter fun d => isClosed_iInter fun _ => isClosed_eq
      ((Character.continuous_eval (Scaffold.label K d S)).comp (continuous_apply v)) continuous_const

theorem LabelLaw.support [MeasurableSpace (LabelSamples P q)] [BorelSpace (LabelSamples P q)]
    {μ : ProbabilityMeasure (LabelSamples P q)} (h : LabelLaw P q μ)
    (hP : MonotoneMap (· ≤ ·) P) (hq : 0 < q) (hq' : q < 1) :
    ∀ ψ ∈ (μ : Measure (LabelSamples P q)).support, SharpLabels P q ψ :=
  Measure.support_subset_of_isClosed (closed_sharp P q) (h.alphabets P hP q hq hq')

end
end ZilberPink.Spectrum.Parity
