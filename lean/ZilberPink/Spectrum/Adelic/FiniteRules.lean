import ZilberPink.Spectrum.Adelic.Completion
import ZilberPink.Spectrum.Adelic.Translations

/-!
# Placing tensors over an adic completion

Grouping, moving positions and translation of the joint
system all pass through the coefficient completion.
-/

namespace ZilberPink.Spectrum.Adelic
open NumberField
noncomputable section
variable {K : Type*} [Field K] [NumberField K] (v : FinitePlace K) {ι : Type}

theorem finite_of_dense (A : Raw ι (Kv v)) {P : Raw ι (Kv v) → Prop}
    (hc : IsClosed {u | P (A.replace u)}) (hp : ∀ T : Raw ι K, P (T.mapField (embed v))) :
    P A :=
  (finite_entries v A.Index).induction_on (p:=fun u => P (A.replace u)) A.val hc fun u => hp ⟨A.site,u⟩

theorem finite_of_dense₂ (A B : Raw ι (Kv v)) {P : Raw ι (Kv v) → Raw ι (Kv v) → Prop}
    (hc : IsClosed {u : (A.Index → Kv v) × (B.Index → Kv v) | P (A.replace u.1) (B.replace u.2)})
    (hp : ∀ S T : Raw ι K, P (S.mapField (embed v)) (T.mapField (embed v))) : P A B :=
  ((finite_entries v A.Index).prodMap (finite_entries v B.Index)).induction_on
    (p:=fun u => P (A.replace u.1) (B.replace u.2)) (A.val,B.val) hc fun u => hp ⟨A.site,u.1⟩ ⟨B.site,u.2⟩

namespace Evaluation
variable [Scaling K] {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (z : Evaluation F τ) (ht : 0 < τ) (hw : ∀ D, 0 ≤ W D) (C : Config ℂ) (v : FinitePlace K)

theorem finite_shift (hd : ∀ a b, W (Config.pair a b) = dist a b) (a : ℂ) (T : Raw C.leg (Kv v)) :
    (shift F hw hd τ a z).finitePrice ht hw C v T = z.finitePrice ht hw (C.move (· + a)) v T := by
  let U := shift F hw hd τ a z
  let D := C.move (· + a)
  refine finite_of_dense v T (P:=fun X => U.finitePrice ht hw C v X = z.finitePrice ht hw D v X)
    (isClosed_eq (U.finite_continuous ht hw C v T) (z.finite_continuous ht hw D v T)) ?_
  intro X
  rw [U.finite_map,z.finite_map]
  rfl

theorem finite_continuous_merge [Fintype ι] [DecidableEq ι] (f : ι → C.leg) (T : Raw ι (Kv v)) :
    Continuous (fun u : T.Index → Kv v => z.finitePrice ht hw C v (Raw.merge f (T.replace u))) :=
  (z.finite_continuous ht hw C v (Raw.merge f T)).comp
    (continuous_pi fun x => continuous_apply (Raw.mergeIndex f T x))

theorem finite_place {D : Config ℂ} (f : D.leg → C.leg) (hf : D.point = C.point ∘ f)
    (T : Raw D.leg (Kv v)) :
    z.finitePrice ht hw D v T = z.finitePrice ht hw C v (Raw.merge f T) := by
  refine finite_of_dense v T (P:=fun X => z.finitePrice ht hw D v X = z.finitePrice ht hw C v (Raw.merge f X))
    (isClosed_eq (z.finite_continuous ht hw D v T) (z.finite_continuous_merge ht hw C v f T)) ?_
  intro X
  change z.finitePrice ht hw D v _ = z.finitePrice ht hw C v ((Raw.merge f X).mapField (embed v))
  rw [z.finite_map,z.finite_map]
  exact z.place ht f hf (.inr v) X

theorem finite_move [Fintype ι] [DecidableEq ι] [Nontrivial ι] (hd : ∀ a b, W (Config.pair a b) = dist a b)
    (x y : ι → ℂ) (T : Raw ι (Kv v)) :
    z.finitePrice ht hw (Config.of y) v T ≤ z.finitePrice ht hw (Config.of x) v T *
      Real.exp (∑ i, dist (y i) (x i) * Real.log (Fintype.card (T.site i))) := by
  let P (X : Raw ι (Kv v)) := z.finitePrice ht hw (Config.of y) v X ≤ z.finitePrice ht hw (Config.of x) v X *
    Real.exp (∑ i, dist (y i) (x i) * Real.log (Fintype.card (X.site i)))
  let b := Real.exp (∑ i, dist (y i) (x i) * Real.log (Fintype.card (T.site i)))
  refine finite_of_dense v T (P:=P) (isClosed_le (z.finite_continuous ht hw (Config.of y) v T)
    ((z.finite_continuous ht hw (Config.of x) v T).mul_const b)) ?_
  intro X
  unfold P
  rw [z.finite_map,z.finite_map]
  exact move F hw hd ht z x y X (.inr v)

end Evaluation
end
end ZilberPink.Spectrum.Adelic

/-!
## Scalar and product rules at a finite place

Here the field is the adic completion at a finite place of the
number field. The laws over the number field extend by continuity
in both tensors and scalars. Extraction still detects every
nonzero coefficient.
-/

namespace ZilberPink.Spectrum.Adelic.Evaluation
open NumberField
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (z : Evaluation F τ) (ht : 0 < τ) (hw : ∀ D, 0 ≤ W D) (C : Config ℂ) (v : FinitePlace K)

private theorem abs_pow (c : K) :
    ‖embed v c‖ ^ (τ / Scaling.factor v) = (Scaled.finiteAbs v c)^τ := by
  change _ = (v.val c ^ (Scaling.factor v)⁻¹)^τ
  rw [← Real.rpow_mul (v.val.nonneg c),inv_mul_eq_div,v.norm_embedding_eq]
  rfl

theorem finite_nonneg (A : Raw C.leg (Kv v)) : 0 ≤ z.finitePrice ht hw C v A := by
  refine finite_of_dense v A (P:=fun T => 0 ≤ z.finitePrice ht hw C v T)
    (isClosed_le continuous_const (z.finite_continuous ht hw C v A)) ?_
  intro T
  rw [z.finite_map]
  exact z.nonneg C (.inr v) T

theorem finite_lower (A : Raw C.leg (Kv v)) (i : A.Index) :
    ‖A.val i‖ ^ (τ / Scaling.factor v) ≤ z.finitePrice ht hw C v A := by
  have hp := div_pos ht (Scaling.pos v)
  let P (u : A.Index → Kv v) := ‖u i‖ ^ (τ / Scaling.factor v) ≤ z.finitePrice ht hw C v (A.replace u)
  have hc : IsClosed {u | P u} := isClosed_le ((continuous_apply i).norm.rpow_const fun _ => .inr hp.le)
    (z.finite_continuous ht hw C v A)
  refine (finite_entries v A.Index).induction_on (p:=P) A.val hc fun x => ?_
  let T : Raw C.leg K := ⟨A.site,x⟩
  change ‖embed v (x i)‖ ^ _ ≤ z.finitePrice ht hw C v (T.mapField (embed v))
  rw [abs_pow,z.finite_map]
  exact (z.val.property C (.inr v) T).2.2 i

theorem finite_pos {A : Raw C.leg (Kv v)} (hA : A.val ≠ 0) : 0 < z.finitePrice ht hw C v A := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hA
  exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hi) _).trans_le (z.finite_lower ht hw C v A i)

theorem finite_one : z.finitePrice ht hw C v .one = 1 := by
  have he : (Raw.one : Raw C.leg K).mapField (embed v) = Raw.one := by simp [Raw.mapField,Raw.one]
  rw [← he,z.finite_map]
  exact z.one ht C (.inr v)

theorem finite_times (A B : Raw C.leg (Kv v)) :
    z.finitePrice ht hw C v (A.times B) = z.finitePrice ht hw C v A * z.finitePrice ht hw C v B := by
  let P := z.finitePrice ht hw C v
  have hc := z.finite_continuous ht hw C v
  let L : (A.Index → Kv v) × (B.Index → Kv v) → (A.times B).Index → Kv v :=
    fun u => ((A.replace u.1).times (B.replace u.2)).val
  have hl : Continuous L := continuous_pi fun i =>
    ((continuous_apply (fun j => (i j).1)).comp continuous_fst).mul
      ((continuous_apply (fun j => (i j).2)).comp continuous_snd)
  refine finite_of_dense₂ v A B (P:=fun X Y => P (X.times Y) = P X * P Y)
    (isClosed_eq ((hc (A.times B)).comp hl) (((hc A).comp continuous_fst).mul ((hc B).comp continuous_snd))) ?_
  intro X Y
  have he : (X.mapField (embed v)).times (Y.mapField (embed v)) = (X.times Y).mapField (embed v) := by
    simp only [Raw.mapField,Raw.times,map_mul]
    rfl
  unfold P
  rw [he,z.finite_map,z.finite_map,z.finite_map]
  exact z.times ht C (.inr v) X Y

theorem finite_scale (A : Raw C.leg (Kv v)) (b : Kv v) :
    z.finitePrice ht hw C v (A.replace (fun i => b * A.val i)) =
      ‖b‖ ^ (τ / Scaling.factor v) * z.finitePrice ht hw C v A := by
  let P (u : Kv v × (A.Index → Kv v)) :=
    z.finitePrice ht hw C v (A.replace (fun i => u.1 * u.2 i)) =
      ‖u.1‖ ^ (τ / Scaling.factor v) * z.finitePrice ht hw C v (A.replace u.2)
  have hc := z.finite_continuous ht hw C v A
  have hp : IsClosed {u | P u} :=
    isClosed_eq (hc.comp (continuous_pi fun i => continuous_fst.mul ((continuous_apply i).comp continuous_snd)))
      ((continuous_fst.norm.rpow_const fun _ => .inr (div_pos ht (Scaling.pos v)).le).mul (hc.comp continuous_snd))
  refine ((dense_finite v).prodMap (finite_entries v A.Index)).induction_on (p:=P) (b,A.val) hp ?_
  rintro ⟨c,x⟩
  let T : Raw C.leg K := ⟨A.site,x⟩
  change z.finitePrice ht hw C v (A.replace (fun i => embed v c * embed v (x i))) =
    ‖embed v c‖ ^ _ * z.finitePrice ht hw C v (T.mapField (embed v))
  simp_rw [← map_mul]
  change z.finitePrice ht hw C v ((T.replace (fun i => c*x i)).mapField (embed v)) = _
  rw [abs_pow,z.finite_map,z.finite_map]
  exact z.scale ht C (.inr v) T c

theorem finite_zero (A : Raw C.leg (Kv v)) : z.finitePrice ht hw C v A = 0 ↔ A.val = 0 := by
  refine ⟨fun h => not_not.mp fun hn => (z.finite_pos ht hw C v hn).ne' h,fun h => ?_⟩
  have hs := z.finite_scale ht hw C v A 0
  have he : (fun i => 0 * A.val i) = A.val := funext fun i => (zero_mul _).trans (congrFun h i).symm
  rwa [he,norm_zero,Real.zero_rpow (div_pos ht (Scaling.pos v)).ne',zero_mul] at hs

theorem finite_relabel {A B : Raw C.leg (Kv v)} (h : A.Relabel B) :
    z.finitePrice ht hw C v A = z.finitePrice ht hw C v B := by
  obtain ⟨e,he⟩ := h
  let f : A.Index → B.Index := fun x i => e i (x i)
  let P (u : B.Index → Kv v) :=
    z.finitePrice ht hw C v (A.replace (u ∘ f)) = z.finitePrice ht hw C v (B.replace u)
  have hc : IsClosed {u | P u} := isClosed_eq
    ((z.finite_continuous ht hw C v A).comp (continuous_pi fun i => continuous_apply (f i)))
    (z.finite_continuous ht hw C v B)
  suffices P B.val by unfold P at this; rwa [show B.val ∘ f = A.val from (funext he).symm] at this
  refine (finite_entries v B.Index).induction_on (p:=P) B.val hc fun x => ?_
  let X : Raw C.leg K := ⟨A.site,x ∘ f⟩
  let Y : Raw C.leg K := ⟨B.site,x⟩
  change z.finitePrice ht hw C v (X.mapField (embed v)) = z.finitePrice ht hw C v (Y.mapField (embed v))
  rw [z.finite_map,z.finite_map]
  exact z.relabel ht C (.inr v) ⟨e,fun _ => rfl⟩

end
end ZilberPink.Spectrum.Adelic.Evaluation

/-!
## Labels and direct sums over an adic completion

At a finite place only the geometric width enters the
direct sum rule. At width zero the rule is maximum.
-/

namespace ZilberPink.Spectrum.Adelic
open NumberField
noncomputable section
variable {K : Type*} [Field K] [NumberField K] (v : FinitePlace K)
    {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem finite_map_diagonal (d : ℕ) :
    (Raw.diagonal d : Raw ι K).mapField (embed v) = Raw.diagonal d := by
  unfold Raw.mapField Raw.diagonal
  congr 1
  funext x
  simp only [map_sum,apply_ite,map_one,map_zero]

private theorem finite_map_plus (A B : Raw ι K) :
    (A.plus B).mapField (embed v) = (A.mapField (embed v)).plus (B.mapField (embed v)) := by
  unfold Raw.mapField Raw.plus
  congr 1
  funext x
  simp only [map_add,map_sum,apply_ite,map_zero]

variable (Ψ : Raw ι (Kv v) → ℝ)
    (hc : ∀ A : Raw ι (Kv v), Continuous (fun u : A.Index → Kv v => Ψ (A.replace u)))

include hc in
private theorem continuous_tagged (A B : Raw ι (Kv v)) :
    Continuous (fun u : (A.Index → Kv v) × (B.Index → Kv v) => Ψ ((A.replace u.1).plus (B.replace u.2))) := by
  classical
  let L : (A.Index → Kv v) × (B.Index → Kv v) → (A.plus B).Index → Kv v :=
    fun u => ((A.replace u.1).plus (B.replace u.2)).val
  suffices Continuous L from (hc (A.plus B)).comp this
  apply continuous_pi
  intro x
  change Continuous (fun u : (A.Index → Kv v) × (B.Index → Kv v) =>
    (∑ y : A.Index, if (fun i => Sum.inl (y i)) = x then u.1 y else 0) +
    (∑ y : B.Index, if (fun i => Sum.inr (y i)) = x then u.2 y else 0))
  apply Continuous.add <;> apply continuous_finsetSum <;> intro i _
  all_goals split_ifs <;> fun_prop

private def directRule (w a b c : ℝ) := if w = 0 then c = max a b else c^w⁻¹ = a^w⁻¹ + b^w⁻¹

include hc in
private theorem extend_finite_direct {w : ℝ} (hw : 0 ≤ w) (φ : Raw ι K → ℝ)
    (hm : ∀ X, Ψ (X.mapField (embed v)) = φ X)
    (hd : ∀ X Y, directRule w (φ X) (φ Y) (φ (X.plus Y))) (A B : Raw ι (Kv v)) :
    directRule w (Ψ A) (Ψ B) (Ψ (A.plus B)) := by
  refine finite_of_dense₂ v A B (P:=fun X Y => directRule w (Ψ X) (Ψ Y) (Ψ (X.plus Y))) ?_ ?_
  · have hh := continuous_tagged v Ψ hc A B
    unfold directRule
    by_cases hz : w = 0
    · simp only [if_pos hz]
      exact isClosed_eq hh (((hc A).comp continuous_fst).max ((hc B).comp continuous_snd))
    simp only [if_neg hz]
    have h := Real.continuous_rpow_const (inv_nonneg.mpr hw)
    exact isClosed_eq (h.comp hh) (((h.comp (hc A)).comp continuous_fst).add ((h.comp (hc B)).comp continuous_snd))
  intro X Y
  rw [← finite_map_plus,hm,hm,hm]
  exact hd X Y

namespace Evaluation
variable [Scaling K] {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (z : Evaluation F τ) (ht : 0 < τ) (hw : ∀ D, 0 ≤ W D) (C : Config ℂ) (v : FinitePlace K)

theorem finite_label (S : Finset C.leg) [Nonempty ↥S] (d : ℕ) (hd : 0 < d) :
    z.finitePrice ht hw C v (Scaffold.label (Kv v) d S) = (d:ℝ)^labelWidth W τ C (.inr v) S := by
  have h : (Scaffold.label K d S).mapField (embed v) = Scaffold.label (Kv v) d S :=
    congrArg (Raw.merge (Subtype.val : ↥S → C.leg)) (finite_map_diagonal v d)
  rw [← h,z.finite_map]
  exact z.label ht C (.inr v) S d hd

theorem finite_direct (S : Finset C.leg) [Nonempty ↥S] (A B : Raw ↥S (Kv v)) :
    let w := labelWidth W τ C (.inr v) S
    let Ψ := fun T : Raw ↥S (Kv v) => z.finitePrice ht hw C v (Raw.merge Subtype.val T)
    if w = 0 then Ψ (A.plus B) = max (Ψ A) (Ψ B)
    else Ψ (A.plus B)^w⁻¹ = Ψ A^w⁻¹ + Ψ B^w⁻¹ := by
  let Ψ (T : Raw ↥S (Kv v)) := z.finitePrice ht hw C v (Raw.merge Subtype.val T)
  have hn : 0 ≤ labelWidth W τ C (.inr v) S := add_nonneg (hw _) le_rfl
  exact extend_finite_direct v Ψ (z.finite_continuous_merge ht hw C v Subtype.val) hn
    (fun T => z.price C (.inr v) (Raw.merge Subtype.val T))
    (fun T => z.finite_map ht hw C v (Raw.merge Subtype.val T)) (z.direct ht C (.inr v) S hw) A B

theorem finite_direct_full (A B : Raw C.leg (Kv v)) :
    let Ψ := z.finitePrice ht hw C v
    if W C = 0 then Ψ (A.plus B) = max (Ψ A) (Ψ B)
    else Ψ (A.plus B)^(W C)⁻¹ = Ψ A^(W C)⁻¹ + Ψ B^(W C)⁻¹ := by
  refine extend_finite_direct v _ (z.finite_continuous ht hw C v) (hw C)
    (z.price C (.inr v)) (z.finite_map ht hw C v) ?_ A B
  intro X Y
  simpa only [directRule,Parity.overhead,add_zero] using z.direct_full ht C (.inr v) hw X Y

end Evaluation
end
end ZilberPink.Spectrum.Adelic

/-!
## Operator bounds at finite places

The largest absolute value of an entry of a matrix bounds
its action in the maximum norm. Testing on basis vectors
recovers this bound. In the adic completion, a rescaling
of the absolute value divides the price exponent by the
scaling factor.
-/

namespace ZilberPink.Spectrum.Adelic
open NumberField
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K]

namespace Operator
variable {I O : Type} [Fintype I] [Fintype O]

open private ultra_sum from ZilberPink.Spectrum.Local.Determinant in
private theorem finite_embedded (v : FinitePlace K) (M : O → I → K) :
    Bound (.inr v) M (‖fun y x => embed v (M y x)‖ ^ (Scaling.factor v)⁻¹) := by
  let A := fun y x => embed v (M y x)
  have hm (y : O) (x : I) : Scaled.finiteAbs v (M y x) ≤ ‖A‖ ^ (Scaling.factor v)⁻¹ := by
    have h := (norm_le_pi_norm (A y) x).trans (norm_le_pi_norm A y)
    change ‖embed v (M y x)‖ ≤ _ at h
    rw [v.norm_embedding_eq] at h
    exact Real.rpow_le_rpow (v.val.nonneg _) h (inv_nonneg.mpr (Scaling.pos v).le)
  intro u r hr hu y
  have ha : 0 ≤ ‖A‖ ^ (Scaling.factor v)⁻¹ := Real.rpow_nonneg (norm_nonneg _) _
  refine ultra_sum (Scaled.finiteAbs v) (Scaled.ultra v) _ _ (mul_nonneg ha hr) ?_
  intro x _
  rw [map_mul]
  exact mul_le_mul (hm y x) (hu x) ((Scaled.finiteAbs v).nonneg _) ha

/-- A maximum-norm operator bound implies the corresponding
bound on every entry, by testing on a basis vector. -/
theorem entry_le_of_bound {L : Type*} [NormedField L] (M : O → I → L)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ u : I → L, ‖act M u‖ ≤ b * ‖u‖) (y : O) (x : I) :
    ‖M y x‖ ≤ b := by
  classical
  let u (i : I) := if i = x then (1:L) else 0
  have hu : ‖u‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
    unfold u
    split_ifs <;> simp
  have he : act M u y = M y x := by simp [act,u]
  rw [← he]
  exact (norm_le_pi_norm _ y).trans ((h u).trans (mul_le_of_le_one_right hb hu))

end Operator

namespace Evaluation
open Operator
variable {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ} (U : Evaluation F τ)
    (ht : 0 < τ) (hw : ∀ D, 0 ≤ W D) (C : Config ℂ) (v : FinitePlace K)
    (X Y : Raw C.leg (Kv v)) (M : ∀ i, Y.site i → X.site i → Kv v)
    (hY : ∀ y, Y.val y = ∑ x, (∏ i, M i (y i) (x i)) * X.val x)
include hY

/-- The entries of the full matrix use the completion's norm. -/
theorem finite_operator_bound {b : ℝ} (hb : 0 ≤ b) (hM : ∀ y x, ‖tensor M y x‖ ≤ b) :
    U.finitePrice ht hw C v Y ≤ U.finitePrice ht hw C v X * b ^ (τ / Scaling.factor v) := by
  let B := fun A : Table X Y (Kv v) => ‖tensor A‖ ^ (Scaling.factor v)⁻¹
  have hc : Continuous B :=
    (continuous_tensor C X Y).norm.rpow_const fun _ => .inr (inv_nonneg.mpr (Scaling.pos v).le)
  have ha (A : Table X Y K) :
      0 ≤ B (mapTable (embed v) A) ∧ Bound (.inr v) (tensor A) (B (mapTable (embed v) A)) := by
    refine ⟨Real.rpow_nonneg (norm_nonneg _) _,?_⟩
    have he : tensor (mapTable (embed v) A) = fun y x => embed v (tensor A y x) := by
      funext y x
      exact (map_prod (embed v) (fun i => A i (y i) (x i)) Finset.univ).symm
    unfold B
    rw [he]
    exact finite_embedded v _
  have h := extend_bound U ht hw C (.inr v) (embed v) X Y (dense_finite v)
    (U.finitePrice ht hw C v) (U.finite_continuous ht hw C v) (U.finite_map ht hw C v) M hY B hc ha
  have hm : ‖tensor M‖ ≤ b := (pi_norm_le_iff_of_nonneg hb).mpr fun y =>
    (pi_norm_le_iff_of_nonneg hb).mpr (hM y)
  unfold B at h
  rw [← Real.rpow_mul (norm_nonneg _),inv_mul_eq_div] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) hm (div_nonneg ht.le (Scaling.pos v).le)) (U.finite_nonneg ht hw C v X))

/-- Site matrices may be bounded separately. -/
theorem finite_operators (b : C.leg → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hM : ∀ i y x, ‖M i y x‖ ≤ b i) :
    U.finitePrice ht hw C v Y ≤ U.finitePrice ht hw C v X * (∏ i, b i) ^ (τ / Scaling.factor v) := by
  refine U.finite_operator_bound ht hw C v X Y M hY (Finset.prod_nonneg fun i _ => hb i) fun y x => ?_
  rw [tensor,norm_prod]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => hM i _ _

end Evaluation
end
end ZilberPink.Spectrum.Adelic
