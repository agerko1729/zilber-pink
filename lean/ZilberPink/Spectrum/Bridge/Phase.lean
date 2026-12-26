import ZilberPink.ThermalBit
import ZilberPink.Spectrum.Adelic.Addition
import ZilberPink.Spectrum.Adelic.Selection

/-!
# Inserting a midpoint bit

The two endpoint alphabets retain their original letters.
The new bit contributes the phase in §A10 of OpenAI,
*Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Phase
noncomputable section
variable {ι : Type} [DecidableEq ι] {K : Type*} [Field K]

def flag (m : ι) : Raw ι K := Raw.merge (fun _ : Unit => m) (Raw.diagonal 2)

def index (X : Raw ι K) (m : ι) : X.Index × Fin 2 ≃ (X.times (flag m)).Index where
  toFun a j := (a.1 j,fun _ => a.2)
  invFun x := (fun j => (x j).1,(x m).2 ⟨(),rfl⟩)
  left_inv _ := rfl
  right_inv x := by
    funext j
    apply Prod.ext
    · rfl
    funext ⟨⟨⟩,h⟩
    change m = j at h
    subst j
    rfl

variable (X : Raw ι K) (l r m : ι) (u : X.site l → Fin 2) (v : X.site r → Fin 2)

def attach : Raw ι K :=
  (X.times (flag m)).replace fun x =>
    (Thermal.phase (u (x l).1) (v (x r).1) ((x m).2 ⟨(),rfl⟩) : K) * X.val (fun j => (x j).1)

theorem attach_val (x : X.Index) (c : Fin 2) :
    (attach X l r m u v).val (index X m (x,c)) = (Thermal.phase (u (x l)) (v (x r)) c : K) * X.val x := rfl

theorem attach_nonzero [CharZero K] (h : ∃ x, X.val x ≠ 0) : ∃ y, (attach X l r m u v).val y ≠ 0 := by
  obtain ⟨x,hx⟩ := h
  refine ⟨index X m (x,0),mul_ne_zero ?_ hx⟩
  have he : Thermal.phase (u (x l)) (v (x r)) 0 ≠ 0 :=
    abs_pos.mp (by rw [Thermal.abs_phase];norm_num)
  exact Rat.cast_ne_zero.mpr he

variable [Fintype ι]

theorem arch_norm (σ : K →+* ℂ) :
    (LocalNorm.archimedean σ).norm (attach X l r m u v) = (Real.sqrt 2)⁻¹ * (LocalNorm.archimedean σ).norm X := by
  let e : X.Index × Fin 2 ≃ (attach X l r m u v).Index := index X m
  have he (x : X.Index) (c : Fin 2) :
      σ ((attach X l r m u v).val (e (x,c))) = (Thermal.phase (u (x l)) (v (x r)) c : ℂ) * σ (X.val x) := by
    rw [show e (x,c) = index X m (x,c) from rfl,attach_val,map_mul,map_ratCast]
  change Real.sqrt (∑ y, ‖σ ((attach X l r m u v).val y)‖^2) = (Real.sqrt 2)⁻¹ * Real.sqrt (∑ x, ‖σ (X.val x)‖^2)
  rw [← e.sum_comp,Fintype.sum_prod_type]
  simp_rw [he]
  rw [Thermal.phase_norm_sq (fun x => σ (X.val x)) (fun x => u (x l)) (fun x => v (x r)),
    Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _),div_eq_inv_mul]

end
end ZilberPink.Spectrum.Phase

/-!
## The dyadic price of a sign matrix

The integral basis changes in the Smith reduction preserve
the price at every finite place. The two entries in the
Smith form are a direct sum of scalars. This gives the cost
of one half of a matched pair in §A10 of OpenAI,
*Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum
open NumberField Thermal Adelic
noncomputable section

namespace Adelic.Operator
variable {I O : Type} [Fintype I] [Fintype O] {K : Type*} [Field K] [NumberField K] [Scaling K]

open private ultra_sum from ZilberPink.Spectrum.Local.Determinant in
theorem bound_integral (v : FinitePlace K) (M : O → I → K)
    (hM : ∀ y x, Scaled.finiteAbs v (M y x) ≤ 1) : Bound (.inr v) M 1 := by
  intro u r hr hu y
  refine ultra_sum (Scaled.finiteAbs v) (Scaled.ultra v) _ _ (mul_nonneg zero_le_one hr) ?_
  intro x _
  rw [map_mul]
  exact mul_le_mul (hM y x) (hu x) ((Scaled.finiteAbs v).nonneg _) zero_le_one

end Adelic.Operator

namespace Signal
variable (K : Type*) [Field K]

private abbrev matrix (A : Matrix Bit Bit ℤ) : Raw Bool K :=
  ⟨fun _ => Bit, fun x => A (x false) (x true)⟩

/-- The integral sign matrix, with the row on the first leg. -/
def Sign : Raw Bool K := matrix K sign

private def two : Raw Bool K := {(Raw.one : Raw Bool K) with val := fun _ => 2}

private def tag : Bit ≃ Unit ⊕ Unit where
  toFun i := if i = 0 then .inl () else .inr ()
  invFun := Sum.elim (fun _ => 0) (fun _ => 1)
  left_inv i := by fin_cases i <;> rfl
  right_inv j := by cases j <;> rfl

private theorem smith_relabel :
    (matrix K !![1,0;0,2]).Relabel (Raw.one.plus (two K)) := by
  classical
  refine ⟨fun _ => tag, fun x => ?_⟩
  change Bool → Bit at x
  simp only [matrix, Raw.plus, two, Raw.one, Fintype.sum_unique, funext_iff, Bool.forall_bool]
  generalize x false = i, x true = j
  have h (k : Bit) : tag k = if k = 0 then Sum.inl () else Sum.inr () := rfl
  erw [h i, h j]
  fin_cases i <;> fin_cases j <;> simp

variable {K} [NumberField K] [Scaling K] {W : Config ℂ → ℝ}
    {F : ModularFamily K W} {τ : ℝ} (U : Evaluation F τ)
    (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)

include ht in
theorem sign_pos (a b : ℂ) (v : Places K) :
    0 < U.price (Config.pair a b) v (Sign K) := by
  refine lt_of_le_of_ne (U.nonneg _ _ _) (Ne.symm fun h => ?_)
  have hz := congrFun ((U.price_zero ht _ _ _).mp h) (fun _ => (0 : Bit))
  change (sign 0 0 : K) = 0 at hz
  norm_num [sign] at hz

include ht hw in
private theorem matrix_le (a b : ℂ) (v : FinitePlace K) (L A R : Matrix Bit Bit ℤ) :
    U.price (Config.pair a b) (.inr v) (matrix K (L*A*R)) ≤
      U.price (Config.pair a b) (.inr v) (matrix K A) := by
  let M : Bool → Bit → Bit → K := Bool.rec (fun y x => L y x) (fun y x => R x y)
  have hM (i : Bool) : Operator.Bound (.inr v) (M i) 1 := by
    refine Operator.bound_integral v _ fun y x => ?_
    cases i <;> exact (Scaled.ultra v).apply_intCast_le_one
  have he (y : (matrix K (L*A*R)).Index) :
      (matrix K (L*A*R)).val y = ∑ x, (∏ i, M i (y i) (x i)) * (matrix K A).val x := by
    rw [← (matrix K A).matrixIndex.sum_comp, Fintype.sum_prod_type]
    simp only [Fintype.prod_bool]
    change ((L*A*R) (y false) (y true) : K) =
      ∑ i, ∑ j, (R j (y true) : K) * (L (y false) i : K) * (A i j : K)
    simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simpa only [Finset.prod_const_one,Real.one_rpow,mul_one] using
    U.operators ht hw (Config.pair a b) (.inr v) _ _ M he (fun _ => 1) (fun _ => zero_le_one) hM

include ht hw in
private theorem smith_price (a b : ℂ) (v : FinitePlace K) :
    U.price (Config.pair a b) (.inr v) (Sign K) =
      U.price (Config.pair a b) (.inr v) (Raw.one.plus (two K)) := by
  obtain ⟨L,L',R,R',_,hl,hr,_,h⟩ := Thermal.smith
  have hh : L' * !![1,0;0,2] * R' = sign := by
    rw [← h,← mul_assoc,← mul_assoc,hl,one_mul,mul_assoc,hr,mul_one]
  refine Eq.trans ?_ (U.relabel ht (Config.pair a b) (.inr v) (smith_relabel K))
  have h₁ := matrix_le U ht hw a b v L' !![1,0;0,2] R'
  have h₂ := matrix_le U ht hw a b v L sign R
  rw [hh] at h₁
  rw [h] at h₂
  exact le_antisymm h₁ h₂

include ht hw in
theorem dyadic_sign (hd : ∀ x y, W (Config.pair x y) = dist x y)
    (a b : ℂ) (g : ℝ) (hg : 0 < g) (hab : dist a b = g/2)
    (v : FinitePlace K) (hv : Scaled.finiteAbs v 2 = 1/2) :
    Real.log (U.price (Config.pair a b) (.inr v) (Sign K)) = Thermal.soft g τ := by
  let C := Config.pair a b
  let P := U.price C (.inr v)
  have h₁ : P Raw.one = 1 := U.one ht C (.inr v)
  have h₂ : P (two K) = (1/2:ℝ)^τ := by
    have he : two K = {(Raw.one : Raw Bool K) with val := fun i => 2 * Raw.one.val i} := by
      simp only [two,Raw.one,mul_one]
    rw [he]
    exact (U.scale ht C (.inr v) Raw.one 2).trans (by
      change Scaled.finiteAbs v 2 ^ τ * P Raw.one = _
      rw [hv,h₁,mul_one])
  have hs : P (Sign K) = P (Raw.one.plus (two K)) := smith_price U ht hw a b v
  have hh := U.direct_full ht C (.inr v) hw Raw.one (two K)
  simp only [Parity.overhead, add_zero, show W C = g/2 from (hd a b).trans hab,
    if_neg (half_pos hg).ne'] at hh
  change P (Raw.one.plus (two K)) ^ (g/2)⁻¹ = P Raw.one ^ (g/2)⁻¹ + P (two K) ^ (g/2)⁻¹ at hh
  rw [← hs,h₁,h₂,Real.one_rpow,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/2),
    Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 1/2),one_div,Real.log_inv] at hh
  have hp : 0 < P (Sign K) := sign_pos U ht a b (.inr v)
  have he : -Real.log 2 * (τ * (g/2)⁻¹) = -2 * (τ * Real.log 2/g) := by
    rw [inv_div]
    ring
  rw [he] at hh
  unfold Thermal.soft
  rw [← hh,Real.log_rpow hp,mul_inv_cancel_left₀ (half_pos hg).ne']

end Signal

namespace Signal
variable {K : Type*} [Field K] [NumberField K] {W : Config ℂ → ℝ}
    {F : ModularFamily K W} {τ : ℝ}

local instance : Scaling K := Scaling.rational K

theorem rational_sign (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)
    (hd : ∀ x y, W (Config.pair x y) = dist x y)
    (a b : ℂ) (g : ℝ) (hg : 0 < g) (hab : dist a b = g/2)
    (v : FinitePlace K) (hv : v ∈ above K Nat.prime_two) :
    Real.log (U.price (Config.pair a b) (.inr v) (Sign K)) = Thermal.soft g τ := by
  refine dyadic_sign U ht hw hd a b g hg hab v ?_
  have h := Scaled.rational_prime_abs v
  rw [(mem_above v Nat.prime_two).mp hv] at h
  simpa only [Nat.cast_ofNat,one_div] using h

end Signal
end
end ZilberPink.Spectrum

/-!
## Two sign matrices supply the midpoint phase

All indices are copied locally. The output, multiplied
by two, is selected from the product with the two wires.
-/

namespace ZilberPink.Spectrum.Phase
open Tensor
noncomputable section
variable {ι : Type} [DecidableEq ι] {K : Type*} [Field K]

def wire (l m : ι) : Raw ι K :=
  Raw.merge (fun b : Bool => if b then l else m) (Signal.Sign K)

private def tap (X : Raw ι K) (l m : ι) (u : X.site l → Fin 2) (j : ι)
    (x : (X.times (flag m)).site j) : (wire (K:=K) l m).site j
  | ⟨false,h⟩ => x.2 ⟨(),h⟩
  | ⟨true,h⟩ => u ((congrArg X.site h.symm).mp x.1)

theorem selection [CharZero K] (X : Raw ι K) (l r m : ι) (u : X.site l → Fin 2) (v : X.site r → Fin 2) :
    let T := (X.times (wire l m)).times (wire r m)
    ∃ f : ∀ j, (attach X l r m u v).site j → T.site j,
      ∀ x, 2 * (attach X l r m u v).val x = T.val (fun j => f j (x j)) := by
  refine ⟨fun j x => ((x.1,tap X l m u j x),tap X r m v j x),fun x => ?_⟩
  let c := (x m).2 ⟨(),rfl⟩
  let a := u (x l).1
  let b := v (x r).1
  let z := X.val (fun j => (x j).1)
  change 2 * ((Thermal.phase a b c:K) * z) = z * (Thermal.sign c a:K) * (Thermal.sign c b:K)
  unfold Thermal.phase
  push_cast
  ring

open private Raw.scale_restr from ZilberPink.Spectrum.DirectSum in
theorem attach_restr [Fintype ι] [CharZero K] (X : Raw ι K) (l r m : ι)
    (u : X.site l → Fin 2) (v : X.site r → Fin 2) :
    (attach X l r m u v).Restr ((X.times (wire l m)).times (wire r m)) := by
  haveI : Nonempty ι := ⟨l⟩
  let Y := attach X l r m u v
  let Z := Y.replace fun x => 2 * Y.val x
  have h : Y.Restr Z := Raw.scale_restr Y _ _ (2:K)⁻¹ (fun _ => (inv_mul_cancel_left₀ two_ne_zero _).symm)
  obtain ⟨f,hf⟩ := selection X l r m u v
  exact h.trans (Raw.restr_of_val f hf)

variable [NumberField K] {Z : Type*} [NormedAddCommGroup Z]
    {W : Config Z → ℝ} {mode : OrderKind} (F : SpectralFamily K mode W)
    (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b) (C : Config Z)
include hw hd

private theorem wire_bound (l m : C.leg) :
    F.prices C (ofRaw (wire l m)) ≤ dist (C.point l) (C.point m) * Real.log 2 := by
  let f (b : Bool) := if b then l else m
  let A := Signal.Sign K
  have h := F.transport hw A (C.point ∘ f) (fun _ => C.point m)
  rw [F.coincident hd,sub_zero] at h
  have he : F.prices (Config.of (C.point ∘ f)) (ofRaw A) = F.prices C (ofRaw (wire l m)) :=
    F.compatible (Config.of (C.point ∘ f)) C f rfl (ofRaw A)
  rw [he] at h
  have hc (b : Bool) : Fintype.card (A.site b) = 2 := Fintype.card_fin _
  simpa [hd,hc,f] using le_of_abs_le h

open private log_mul_le from ZilberPink.Spectrum.Transport in
theorem attach_bound (X : Raw C.leg K) (l r m : C.leg) (u : X.site l → Fin 2) (v : X.site r → Fin 2)
    {g : ℝ} (hg : dist (C.point l) (C.point m) + dist (C.point m) (C.point r) ≤ g) :
    F.prices C (ofRaw (attach X l r m u v)) ≤ F.prices C (ofRaw X) + g * Real.log 2 := by
  have hf : MonotoneMap (· ≤ ·) (F.eval C) := fun _ _ h => F.mono C _ _ (mode.of_le h)
  have hr := mul_le_mul_of_nonneg_left (log_mono (F.eval C) hf (restricts.mpr (attach_restr X l r m u v))) (hw C)
  have hp (A B : Raw C.leg K) : F.prices C (ofRaw (A.times B)) ≤ F.prices C (ofRaw A) + F.prices C (ofRaw B) :=
    (mul_le_mul_of_nonneg_left (log_mul_le (F.eval C) hf (ofRaw A) (ofRaw B)) (hw C)).trans_eq (mul_add ..)
  refine hr.trans ((hp _ _).trans ((add_le_add (hp _ _) le_rfl).trans ?_))
  rw [add_assoc]
  refine add_le_add le_rfl ((add_le_add (wire_bound F hw hd C l m) (wire_bound F hw hd C r m)).trans ?_)
  rw [← add_mul,dist_comm (C.point r)]
  exact mul_le_mul_of_nonneg_right hg (Real.log_pos one_lt_two).le

end
end ZilberPink.Spectrum.Phase

/-!
## The uniform archimedean cost of a midpoint bit

Regroup the output at each site to retain the spectator
and the input in their old format. The phase is then the
same operation on an arbitrary array in this format.
-/

namespace ZilberPink.Spectrum.Phase
open NumberField Adelic Tensor
noncomputable section
variable {K : Type*} [Field K]

section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (f : ι → κ) (D : Raw κ K) (X : Raw ι K) (m : ι)

private def group (j : κ) :
    (D.times (Raw.merge f (X.times (flag m)))).site j ≃
      ((D.times (Raw.merge f X)).times (flag (f m))).site j where
  toFun x := ((x.1,fun i => (x.2 i).1),fun i => (x.2 ⟨m,i.2⟩).2 ⟨i.val,rfl⟩)
  invFun x := (x.1.1,fun i => (x.1.2 i,fun t => x.2 ⟨t.val,(congrArg f t.2).trans i.2⟩))
  left_inv x := by
    apply Prod.ext
    · rfl
    funext i
    apply Prod.ext
    · rfl
    obtain ⟨i,hi⟩ := i
    funext t
    obtain ⟨t,ht⟩ := t
    change m = i at ht
    subst i
    rfl
  right_inv _ := rfl

end

variable [NumberField K] [Scaling K] {W : Config ℂ → ℝ} (F : ModularFamily K W)
    (hw : ∀ D, 0 ≤ W D) (hd : ∀ a b, W (Config.pair a b) = dist a b)
    (C : Config ℂ) (w : InfinitePlace K) (X : Raw C.leg K)
    (l r m : C.leg) (u : X.site l → Fin 2) (v : X.site r → Fin 2)
    {g : ℝ} (hg : dist (C.point l) (C.point m) + dist (C.point m) (C.point r) ≤ g)
include hw hd hg

theorem uniform : Uniform F C C (.inl w) X (attach X l r m u v) (g * Real.log 2) (Real.sqrt 2)⁻¹ := by
  intro B f h hi hf hh D
  have he : h = f := funext fun i => hi (congrFun (hh.symm.trans hf) i)
  subst h
  let P := D.times (Raw.merge f X)
  let Q := D.times (Raw.merge f (attach X l r m u v))
  let a (x : P.site (f l)) := u (x.2 ⟨l,rfl⟩)
  let b (x : P.site (f r)) := v (x.2 ⟨r,rfl⟩)
  let R (s : P.Index → K) := attach (P.replace s) (f l) (f r) (f m) a b
  let L : (P.Index → K) →+ (Q.Index → K) :=
    { toFun := fun s x => (R s).val (fun j => group f D X m j (x j))
      map_zero' := funext fun _ => mul_zero _
      map_add' := fun _ _ => funext fun _ => mul_add _ _ _ }
  refine ⟨L, funext fun _ => mul_left_comm _ _ _,fun s => ?_⟩
  let N := LocalNorm.archimedean (ι:=B.leg) w.embedding
  have hR : (Q.replace (L s)).Relabel (R s) := ⟨group f D X m,fun _ => rfl⟩
  change N.norm (Q.replace (L s)) ≤ _ ∧ (ofRaw (Q.replace (L s)) ≠ 0 → _)
  refine ⟨?_,fun _ => ?_⟩
  · rw [hR.elim (N.reindex _ _)]
    exact (arch_norm (P.replace s) (f l) (f r) (f m) a b w.embedding).le
  change F.prices B (ofRaw (Q.replace (L s))) ≤ _
  rw [Tensor.eq_iff.mpr hR.same]
  rw [hf] at hg
  exact attach_bound F hw hd B (P.replace s) (f l) (f r) (f m) a b hg

theorem arch_attach {τ : ℝ} (ht : 0 < τ) (U : Evaluation F τ) (hX : ∃ x, X.val x ≠ 0) :
    Real.log (U.price C (.inl w) (attach X l r m u v)) ≤
      Real.log (U.price C (.inl w) X) + g * Real.log 2 - τ/2 * Real.log 2 := by
  have h := (uniform F hw hd C w X l r m u v hg).bound ht (by positivity) U
  have hp : 0 < U.price C (.inl w) X := Point.positive F τ U.val C (.inl w) ⟨X,hX⟩
  have hq : 0 < U.price C (.inl w) (attach X l r m u v) :=
    Point.positive F τ U.val C (.inl w) ⟨_,attach_nonzero X l r m u v hX⟩
  have hb : 0 < (Real.sqrt 2)⁻¹ := by positivity
  refine (Real.log_le_log hq h).trans_eq ?_
  change Real.log (U.price C (.inl w) X * Real.exp (g * Real.log 2) * (Real.sqrt 2)⁻¹ ^ τ) = _
  rw [Real.log_mul (mul_ne_zero hp.ne' (Real.exp_ne_zero _)) (Real.rpow_pos_of_pos hb τ).ne',
    Real.log_mul hp.ne' (Real.exp_ne_zero _),Real.log_exp,Real.log_rpow hb,Real.log_inv,Real.log_sqrt (by norm_num)]
  ring

end
end ZilberPink.Spectrum.Phase
