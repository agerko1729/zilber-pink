import ZilberPink.ArithmeticJets.Registers
import ZilberPink.Spectrum.Volumes.Experiment

/-!
# Placed factors of the padded register

The first external register is the one paired with the main register.
For each external register, slot `k` holds the upper reading and its
spectator. The other three slots hold the remaining padding pairs.
-/

namespace ZilberPink.CauchyGate.WireProgram.Cloud
open Trace Entropy FrameTaylor
noncomputable section
set_option synthInstance.maxSize 4096

variable (D : Type) (t s N d c : ℕ)

abbrev External := Digits D (t+s) N × Extra D s N × (Fin d ⊕ Fin d)

private def collect :
    (Fin d ⊕ Fin d) × Register D t s N d c ≃
      Digits D (t+s) N × (Fin (c+1) → External D t s N d) where
  toFun x := (fun i => (x.2.1 i).2, Fin.cons (fun i => (x.2.1 i).1,x.2.2.1,x.1) x.2.2.2)
  invFun y := ((y.2 0).2.2, fun i => ((y.2 0).1 i,y.1 i), (y.2 0).2.1,Fin.tail y.2)
  left_inv x := by simp
  right_inv y := by simp

/-- Read the main labels and then the external registers in order. -/
def registers : Index D t s N d c ≃ Digits D (t+s) N × (Fin (c+1) → External D t s N d) :=
  (Equiv.sumProdDistrib ..).symm.trans (collect D t s N d c)

theorem registers_eq (v : Fin d ⊕ Fin d) (r : Register D t s N d c) :
    registers D t s N d c (Equiv.sumProdDistrib _ _ _ (v,r)) =
      (fun i => (r.1 i).2, Fin.cons (fun i => (r.1 i).1,r.2.1,v) r.2.2) := by
  unfold registers
  rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

abbrev Cold := Digits D (t+s) N × (Fin (c+1) → Low D t N × (Fin d ⊕ Fin d))

/-- The cold factor at the origin and the individual slot factors. -/
def Parts : Option (Channel c) → Type
  | none => Cold D t s N d c
  | some _ => Digits D s N

instance [Fintype D] [DecidableEq D] (j : Option (Channel c)) :
    Fintype (Parts D t s N d c j) := by
  cases j <;> unfold Parts <;> infer_instance

instance [NeZero d] (j : Option (Channel c)) : Nonempty (Parts D t s N d c j) := by
  cases j <;> unfold Parts <;> infer_instance

private def splitSlot (k : Fin 4) :
    External D t s N d ≃ (Low D t N × Slots D s N) × (Fin d ⊕ Fin d) :=
  (Equiv.prodAssoc ..).symm.trans ((endpoint D t s N k).prodCongr (Equiv.refl _))

private def splitParts :
    Digits D (t+s) N × (Fin (c+1) → (Low D t N × Slots D s N) × (Fin d ⊕ Fin d)) ≃
      (∀ j, Parts D t s N d c j) where
  toFun x
    | none => (x.1, fun a => ((x.2 a).1.1,(x.2 a).2))
    | some (a,k,false) => ((x.2 a).1.2 k).1
    | some (a,k,true) => ((x.2 a).1.2 k).2
  invFun y := ((y none).1, fun a =>
    ((((y none).2 a).1, fun k => (y (some (a,k,false)), y (some (a,k,true)))), ((y none).2 a).2))
  left_inv _ := rfl
  right_inv y := by
    funext j
    rcases j with _|⟨a,k,_|_⟩ <;> rfl

/-- Assemble the placed factors into an actual mode and register index. -/
def layout (k : Fin 4) : (∀ j, Parts D t s N d c j) ≃ Index D t s N d c :=
  ((registers D t s N d c).trans
    (((Equiv.refl _).prodCongr (Equiv.piCongrRight fun _ => splitSlot D t s N d k)).trans
      (splitParts D t s N d c))).symm

theorem layout_cold (k : Fin 4) (x : Index D t s N d c) :
    let r := registers D t s N d c x
    (layout D t s N d c k).symm x none =
      (r.1, fun a => ((separate D t s N (r.2 a).1).1,(r.2 a).2.2)) := rfl

theorem layout_reading (k : Fin 4) (x : Index D t s N d c) (a : Fin (c+1)) :
    let r := (registers D t s N d c x).2 a
    let y := (layout D t s N d c k).symm x
    y (some (a,k,false)) = (fun i => upperLabels (r.1 i)) ∧ y (some (a,k,true)) = r.2.1.1 := by
  let r := (registers D t s N d c x).2 a
  have he := (endpoint_reading k r.1 r.2.1).2
  exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩

theorem layout_padding (k : Fin 4) (x : Index D t s N d c) (a : Fin (c+1)) (i : Fin 3) :
    let j := Equiv.swap 0 k i.succ
    let y := (layout D t s N d c k).symm x
    (y (some (a,j,false)), y (some (a,j,true))) =
      ((registers D t s N d c x).2 a).2.1.2 i := by
  let r := (registers D t s N d c x).2 a
  change (Fin.cons ((separate D t s N r.1).2, r.2.1.1) r.2.1.2 : Slots D s N)
    (Equiv.swap 0 k (Equiv.swap 0 k i.succ)) = r.2.1.2 i
  simp

variable [Fintype D] [DecidableEq D]

theorem parts_log (hd : 0 < d) (j : Option (Channel c)) :
    Real.log (Fintype.card (Parts D t s N d c j) : ℝ) = logDim D t s N d c j := by
  cases j with
  | some _ => rfl
  | none =>
    have h : Fintype.card (Cold D t s N d c) =
        (2*d)^(c+1) * 2^(N * Fintype.card (Wire D) * ((t+s)+(c+1)*t)) := by
      unfold Cold Low Digits
      simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_sum,Fintype.card_fin,
        ZMod.card,← two_mul,mul_pow,← pow_mul]
      ring
    change Real.log (Fintype.card (Cold D t s N d c) : ℝ) = _
    rw [h, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    rfl

end
end ZilberPink.CauchyGate.WireProgram.Cloud

/-!
## Adelic budgets for normalized arithmetic rows

The finite logarithmic bounds are divided by the scaling factor, which
cancels against the change of weights in the product formula.
-/

namespace ZilberPink.Thermal.Rows
open NumberField FrameTaylor CauchyGate Precision.LineApprox Real Function ZilberPink.Spectrum

noncomputable section

variable {L : FieldOfConstants} [NumberField L] {q l m : ℕ}
    (A : Matrix (Fin q) (Fin l) ℚ) (p : Fin q ↪ Fin l)
    (V : Fin l → Matrix (Fin m) (Fin m) L)

/-- The fixed part of the budget, independent of the mode and truncation lengths. -/
def meanOffset (K : ℕ) (E : ℝ) (b : FinitePlace L → ℝ) : ℝ :=
  ((∑ w : InfinitePlace L, (w.mult : ℝ) * archOffset A p K E w) +
    ∑ᶠ v, finOffset A p K b v) / Module.finrank ℚ L

theorem meanOffset_nonneg {K : ℕ} {E : ℝ} {b : FinitePlace L → ℝ}
    (hE : 0 ≤ E) (hb : ∀ v, 1 ≤ b v) : 0 ≤ meanOffset A p K E b :=
  div_nonneg (add_nonneg (Finset.sum_nonneg fun w _ =>
    mul_nonneg (Nat.cast_nonneg _) (archOffset_nonneg A p hE w))
    (finsum_nonneg fun v => finOffset_nonneg A p v (hb v))) (Nat.cast_nonneg _)

private theorem sum_support {α : Type*} {f : α → ℝ} (hf : HasFiniteSupport f) :
    HasSum f (∑ᶠ v, f v) := by
  rw [← tsum_eq_finsum (L := SummationFilter.unconditional α) hf]
  exact (summable_of_hasFiniteSupport hf).hasSum

variable [Scaling L]

private theorem finite_part (x y : FinitePlace L → ℝ) (c : ℝ)
    (hx : HasFiniteSupport x) (hy : HasFiniteSupport y) :
    HasSum (fun v => Scaled.weight (.inr v) * ((x v + c * y v) / Scaling.factor v))
      (((∑ᶠ v, x v) + c * (∑ᶠ v, y v)) / Module.finrank ℚ L) := by
  refine (((sum_support hx).add ((sum_support hy).mul_left c)).div_const
    (Module.finrank ℚ L : ℝ)).congr_fun fun v => ?_
  change ((1:ℕ):ℝ) / _ * Scaling.factor v * ((x v + c*y v) / Scaling.factor v) = _
  rw [Nat.cast_one, mul_assoc, mul_div_cancel₀ _ (Scaling.pos v).ne']
  ring

private theorem infinite_part (x y : InfinitePlace L → ℝ) (c : ℝ) :
    (∑ v, Scaled.weight (.inl v) * (x v + c * y v)) =
      ((∑ v, (v.mult : ℝ) * x v) + c * (∑ v, (v.mult : ℝ) * y v)) /
        Module.finrank ℚ L := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  change (v.mult : ℝ) / _ * (x v + c*y v) = _
  ring

variable {S : Finset L} {b : FinitePlace L → ℝ} {E C H : ℝ} {Q K d e : ℕ}
    {k : Fin l → ℕ}
    (h : ∀ j, PlaceBounds S b E C H Q (k j) d e (V j)) (hk : ∀ j, k j ≤ K)
    (hQ : 0 < Q) (hE : 0 ≤ E) (hb : ∀ v, 1 ≤ b v) (hs : HasFiniteMulSupport b)

/-- A simultaneous operator and entry budget, for any scaling of the finite places. -/
def budget : Adelic.MatrixBounds (normalized A p V) where
  b := Sum.elim
    (fun w => archOffset A p K E w + 24*K*((d:ℝ)+e)*infiniteRate S w)
    (fun v => (finOffset A p K b v + 24*K*((d:ℝ)+e)*finiteRate S Q v) / Scaling.factor v)
  nonneg := by
    rintro (w|v)
    · exact add_nonneg (archOffset_nonneg A p hE w)
        (mul_nonneg (by positivity) (infiniteRate_nonneg S w))
    · exact div_nonneg (add_nonneg (finOffset_nonneg A p v (hb v))
        (mul_nonneg (by positivity) (finiteRate_nonneg S Q hQ v))) (Scaling.pos v).le
  operator := by
    intro w x
    simpa only [InfinitePlace.mk_embedding, Sum.elim_inl] using
      operator_bound A p V h hk hE w.embedding x
  entry := by
    intro v i j
    have hv := Real.rpow_le_rpow (v.val.nonneg _) (finite_bound A p V h hk hQ v (hb v) i j)
      (inv_nonneg.mpr (Scaling.pos v).le)
    rw [← Real.exp_mul, ← div_eq_mul_inv] at hv
    exact hv
  summable := (finite_part _ _ _ (support_finOffset A p hs) (support_finiteRate S Q hQ)).summable

/-- The slope depends only on the common length bound and the input coordinates. -/
theorem budget_total :
    (budget A p V h hk hQ hE hb hs).total =
      meanOffset A p K E b + 24*K*((d:ℝ)+e)*
        (log 8 + (∑ x ∈ S, absoluteHeight x) + log (Q:ℝ)) := by
  unfold Adelic.MatrixBounds.total Adelic.MatrixBounds.finiteTotal
  simp only [budget, Sum.elim_inl, Sum.elim_inr]
  rw [infinite_part, (finite_part _ _ _ (support_finOffset A p hs)
    (support_finiteRate S Q hQ)).tsum_eq, ← mean_rate S Q hQ, meanOffset]
  ring

/-- For transported coordinates the slope can be computed in the original field. -/
theorem budget_coordinates {U : FieldOfConstants} [NumberField U]
    (P T : Finset U) (f : U →+* L) (hS : S = factors (P.image f) (T.image f)) :
    (budget A p V h hk hQ hE hb hs).total =
      meanOffset A p K E b + 24*K*((d:ℝ)+e)*(coordinateCost P T + log (Q:ℝ)) := by
  rw [budget_total, hS, ← coordinateCost_map P T f, coordinateCost]

end
end ZilberPink.Thermal.Rows

/-!
## Arithmetic matrices on the padded register

The row normalization uses the same numbering of modes and labels at
each place. The mode cost and arithmetic offset are independent of
replication. Only the external slot factors can have nonzero height.
-/

namespace ZilberPink.CauchyGate.WireProgram.Cloud
open Trace Entropy FrameTaylor NumberField Thermal Precision.LineApprox
open ZilberPink.Spectrum
noncomputable section
set_option synthInstance.maxSize 4096

variable {L : FieldOfConstants} [NumberField L]

/-- Logarithmic cost per mode for a common bound on program length. -/
def slope (S : Finset L) (Q K m : ℕ) : ℝ :=
  24*K*(1+(m:ℝ))*(Real.log 8 + (∑ x ∈ S, absoluteHeight x) + Real.log Q)

theorem slope_coordinates {U : FieldOfConstants} [NumberField U]
    (P T : Finset U) (f : U →+* L) (Q K m : ℕ) :
    slope (factors (P.image f) (T.image f)) Q K m =
      24*K*(1+(m:ℝ))*(coordinateCost P T + Real.log Q) := by
  rw [slope, ← coordinateCost_map P T f, coordinateCost]

variable [Scaling L] (D : Type) [Fintype D] [DecidableEq D] (t s N d c : ℕ) [NeZero d]
    (slot : Fin 4) (σ : L →+* ℂ) (y : Channel c → ℝ) {q l : ℕ} (z : Fin l → ℝ)
    (A : Matrix (Fin q) (Fin l) ℚ) (p : Fin q ↪ Fin l)
    (V : Fin l → Matrix (Fin (Fintype.card (Index D t s N d c)))
      (Fin (Fintype.card (Index D t s N d c))) L)
    (hp : (Rows.minor A p).det ≠ 0) (hV : ∀ j, (V j).det = 1) (hq : 0 < q)
    {S : Finset L} {b : FinitePlace L → ℝ} {E C₀ H : ℝ} {Q K m : ℕ} {k : Fin l → ℕ}
    (h : ∀ j, PlaceBounds S b E C₀ H Q (k j) d (m*d) (V j)) (hk : ∀ j, k j ≤ K)
    (hQ : 0 < Q) (hE : 0 ≤ E) (hb : ∀ v, 1 ≤ b v) (hs : Function.HasFiniteMulSupport b)

/-- Use the actual external slot readings and put the main register and modes at zero. -/
def scored : Adelic.ScoredMatrix L where
  q := q
  d := Fintype.card (Index D t s N d c)
  l := l
  κ := Option (Channel c)
  labels := inferInstance
  eqLabels := inferInstance
  inhabitedLabels := inferInstance
  D := Parts D t s N d c
  ordinary _ := inferInstance
  inhabitedFactors _ := inferInstance
  e := (layout D t s N d c slot).trans (Fintype.equivFin _)
  T := Rows.normalized A p V
  σ := σ
  pivot := Rows.pivots A p V hp hV hq Fintype.card_pos σ
  height := placement y
  score := z
  bounds := Rows.budget A p V h hk hQ hE hb hs

local notation "M" => scored D t s N d c slot σ y z A p V hp hV hq h hk hQ hE hb hs

theorem scored_budget :
    (M).bounds.total = Rows.meanOffset A p K E b + slope S Q K m * d := by
  change (Rows.budget A p V h hk hQ hE hb hs).total = _
  rw [Rows.budget_total, slope, Nat.cast_mul]
  ring

theorem scored_heated : (M).heated = heated D t s N d c y := by
  unfold Adelic.ScoredMatrix.heated heated
  exact Finset.sum_congr rfl fun j _ => parts_log D t s N d c (NeZero.pos d) j

/-- The two log dimension bounds are per replica. The budget for the
heated factors is independent of the size of the cold main register. -/
theorem scored_controls (u : Thermal.Scale) {n B : ℕ} (hN : N = n*B)
    {C A₀ w c₀ R : ℝ}
    (hcut : temperature n B * d ≤ 2*u.eta*Real.sqrt u.r)
    (hf : Real.log q + ((c+1)*8+1 : ℕ)*Real.log l ≤ C) (hr : u.signal ≤ C*R)
    (htot : (Fintype.card (Wire D) * ((t+s)+(c+1)*(t+8*s)) : ℕ)*Real.log 2 ≤ C*(u.m+u.r))
    (hhot : (Fintype.card (Wire D) * ((c+1)*8*s) : ℕ)*Real.log 2 ≤ C*u.r)
    (hw : (c+1 : ℕ) ≤ w) (hc : (c+1 : ℕ)*Real.log 2 ≤ c₀)
    (hoff : Rows.meanOffset A p K E b ≤ A₀) (ha : slope S Q K m ≤ C*(1+u.h+u.m))
    (hz : ∀ j, |z j| ≤ C*u.signal) (hy : ∀ j, |y j| ≤ C*temperature n B*u.k) :
    (M).Controls u n B C A₀ w c₀ R d := by
  have hd : 0 < d := NeZero.pos d
  have hw₀ : 0 ≤ w := (Nat.cast_nonneg _).trans hw
  have hc₀ : 0 ≤ c₀ := le_trans (by positivity) hc
  have hlog : 0 ≤ Real.log ((d:ℝ)+1) := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg d))
  have hmode : (c+1 : ℕ)*Real.log (2*(d:ℝ)) ≤ w*Real.log ((d:ℝ)+1) + c₀ := by
    rw [Real.log_mul (by norm_num) (by positivity), mul_add, add_comm]
    refine add_le_add ?_ hc
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (le_add_of_nonneg_right zero_le_one))
      (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right hw hlog)
  have hrep {a : ℕ} {x : ℝ} (hx : (Fintype.card (Wire D)*a : ℕ)*Real.log 2 ≤ C*x) :
      (N*Fintype.card (Wire D)*a : ℕ)*Real.log 2 ≤ (n:ℝ)*B*C*x := by
    rw [hN, mul_assoc (n*B)]
    simpa only [Nat.cast_mul, mul_assoc] using
      mul_le_mul_of_nonneg_left hx (show 0 ≤ (n:ℝ)*B by positivity)
  refine ⟨Nat.cast_nonneg _,hcut,?_,?_,hr,?_,?_,?_,hz,?_⟩
  · change Placement.flagCost (Option (Channel c)) q l ≤ C
    rwa [Placement.flagCost, Fintype.card_option, channel_card]
  · exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg l))).trans hf
  · change Real.log (Fintype.card (Index D t s N d c) : ℝ) ≤ _
    rw [index_log D t s N d c hd]
    linarith only [hrep htot,hmode]
  · rw [scored_budget]
    exact add_le_add hoff (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _))
  · rw [scored_heated]
    exact ((heated_le D t s N d c hd y).trans (hrep hhot)).trans
      ((le_add_of_nonneg_right (mul_nonneg hw₀ hlog)).trans (le_add_of_nonneg_right hc₀))
  · rintro (_|j)
    · change |(0:ℝ)| ≤ _
      rw [abs_zero]
      exact (abs_nonneg _).trans (hy (0,0,false))
    exact hy j

end
end ZilberPink.CauchyGate.WireProgram.Cloud
