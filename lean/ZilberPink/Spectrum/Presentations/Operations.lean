import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import ZilberPink.Spectrum.Adelic.ComplexOperators
import ZilberPink.Spectrum.Presentations.Equations

/-!
# Euclidean operator bounds for a shared column label

Bundling n operators into a single horizontal block multiplies the
norm bound by at most the square root of n. Forgetting a singleton
label on the hub preserves the Euclidean norm.
-/

namespace ZilberPink.Spectrum.Adelic.Operator.ComplexBound
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ} {M : Fin n → Y → X → ℂ} {b : ℝ}

private theorem sum_sq (z : Fin n → ℂ) : ‖∑ k, z k‖^2 ≤ n * ∑ k, ‖z k‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1:ℝ)) (fun k => ‖z k‖)

theorem bundle_sqrt (hM : ∀ k, ComplexBound (M k) b) :
    ComplexBound (fun y (p : X × Fin n) => M p.2 y p.1) (Real.sqrt n * b) := by
  intro u
  let v (k : Fin n) (x : X) := u (x,k)
  have he (y) : act (fun y (p : X × Fin n) => M p.2 y p.1) u y = ∑ k, act (M k) (v k) y := by
    change (∑ p : X × Fin n, M p.2 y p.1 * u p) = _
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    rfl
  simp_rw [he]
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),mul_assoc]
  refine (Finset.sum_le_sum fun y _ => sum_sq (fun k => act (M k) (v k) y)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  refine (Finset.sum_le_sum fun k _ => hM k (v k)).trans_eq ?_
  rw [← Finset.mul_sum,Finset.sum_comm,Fintype.sum_prod_type]

theorem bundle (hb : 0 ≤ b) (hM : ∀ k, ComplexBound (M k) b) :
    ComplexBound (fun y (p : X × Fin n) => M p.2 y p.1) (n * b) := by
  have hn : Real.sqrt n ≤ (n:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨Nat.cast_nonneg _,by exact_mod_cast (show n ≤ n^2 from Nat.le_self_pow (by decide) n)⟩
  intro u
  refine (bundle_sqrt hM u).trans ?_
  gcongr

theorem hub_unit (I : Type) [Fintype I] [DecidableEq I] :
    ComplexBound (fun i (p : I × Unit) => if p.1 = i then (1:ℂ) else 0) 1 := by
  intro u
  have he (i) : act (fun i (p : I × Unit) => if p.1 = i then (1:ℂ) else 0) u i = u (i,()) := by
    change (∑ p : I × Unit, (if p.1 = i then 1 else 0) * u p) = _
    simp [Fintype.sum_prod_type,ite_mul]
  simp [he,Fintype.sum_prod_type]

end
end ZilberPink.Spectrum.Adelic.Operator.ComplexBound

/-!
## A shared label on the cloud

Only the column legs carry the label. Its cost is bounded
independently of the hub position.
-/

namespace ZilberPink.Spectrum
noncomputable section

namespace Raw

def cloudTag (κ : Type) [Fintype κ] [DecidableEq κ] (n : ℕ) : Raw (Option κ) ℂ :=
  rows (I:=Unit) (fun _ => Fin n) (fun _ x => (diagonal n : Raw κ ℂ).val x)

open private Local.diag_val from ZilberPink.Spectrum.Local.Alphabets in
theorem cloudTag_label (κ : Type) [Fintype κ] [DecidableEq κ] [Nonempty κ] (n : ℕ) :
    (Scaffold.label ℂ n (Finset.univ.image (some : κ → Option κ))).Relabel (cloudTag κ n) := by
  let S := Finset.univ.image (some : κ → Option κ)
  let p (i : κ) : ↥S := ⟨some i,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hp : Function.Surjective p := by
    rintro ⟨j,hj⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact ⟨i,rfl⟩
  let X := Scaffold.label ℂ n S
  letI : IsEmpty {j : ↥S // j.val = none} := ⟨by
    rintro ⟨j,hj⟩
    obtain ⟨i,rfl⟩ := hp j
    cases hj⟩
  let e : X.site none ≃ Unit := Equiv.ofUnique ({j : ↥S // j.val = none} → Fin n) Unit
  let f (i : κ) : X.site (some i) ≃ Fin n :=
    { toFun x := x ⟨p i,rfl⟩
      invFun t _ := t
      left_inv x := funext fun j => congrArg x (Subtype.ext (Subtype.ext j.2.symm))
      right_inv _ := rfl }
  refine ⟨Option.rec e f,fun x => ?_⟩
  let y : ↥S → Fin n := fun j => x j.val ⟨j,rfl⟩
  let i := Classical.arbitrary κ
  change (diagonal n : Raw ↥S ℂ).val y = (diagonal n : Raw κ ℂ).val (y ∘ p)
  rw [Local.diag_val (p i),Local.diag_val i]
  exact if_congr ⟨fun h j => h (p j),fun h j => by obtain ⟨k,rfl⟩ := hp j; exact h k⟩ rfl rfl

end Raw

namespace Adelic.Evaluation
open NumberField
variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)
    (hd : ∀ a b, W (Config.pair a b) = dist a b)
    {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] (h : κ → ℝ) (v : InfinitePlace K)

include hd in
theorem complex_cloudTag (n : ℕ) (hn : 0 < n) (a : ℝ) :
    U.complexPrice ht hw ((Placement.plane h).config a) v (Raw.cloudTag κ n) ≤
      (n:ℝ)^((∑ j, |h j|) + τ/2) := by
  let S := Finset.univ.image (some : κ → Option κ)
  haveI : Nonempty ↥S := ⟨⟨some (Classical.arbitrary κ),Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩
  let C := Config.of (fun _ : Option κ => (0:ℂ))
  have hw' : W (Config.of (fun _ : Bool × ↥S => (0:ℂ))) = 0 := by
    refine le_antisymm ?_ (hw _)
    have hl := F.width_le_of_range hw (fun _ : Bool × ↥S => (0:ℂ))
      (Config.pair (0:ℂ) 0).point (fun _ => ⟨false,rfl⟩)
    rw [hd,dist_self] at hl
    exact hl
  have hc : U.complexPrice ht hw C v (Raw.cloudTag κ n) = (n:ℝ)^(τ/2) := by
    rw [← U.complex_relabel ht hw C v (Raw.cloudTag_label κ n),U.complex_label ht hw C v S n hn]
    change (n:ℝ)^(W (Config.of (fun _ : Bool × ↥S => (0:ℂ))) + τ/2) = _
    rw [hw',zero_add]
  have hb := U.complex_move ht hw v hd C.point ((Placement.plane h).site a) (Raw.cloudTag κ n)
  rw [hc,Fintype.sum_option] at hb
  change _ ≤ (n:ℝ)^(τ/2) * Real.exp (dist (a:ℂ) 0 * Real.log (Fintype.card Unit) +
    ∑ j, dist (⟨0,h j⟩:ℂ) 0 * Real.log (Fintype.card (Fin n))) at hb
  have he (j : κ) : dist (⟨0,h j⟩:ℂ) 0 = |h j| := by
    simp [dist_zero_right,Complex.norm_def,Complex.normSq_apply,← pow_two,Real.sqrt_sq_eq_abs]
  simp only [Fintype.card_unit,Nat.cast_one,Real.log_one,mul_zero,zero_add,he,Fintype.card_fin,
    ← Finset.sum_mul] at hb
  rw [Real.rpow_add (Nat.cast_pos.mpr hn),Real.rpow_def_of_pos (Nat.cast_pos.mpr hn),
    mul_comm (Real.log n),mul_comm]
  exact hb

end Adelic.Evaluation

end
end ZilberPink.Spectrum

/-!
## Sums of restrictions on the cloud

A shared column label selects the same summand at every leg,
while the hub keeps its row.
-/

namespace ZilberPink.Spectrum.Raw
noncomputable section
variable {κ I : Type} [Fintype κ] [DecidableEq κ] {n : ℕ}
    (D E : κ → Type) [∀ i, Fintype (D i)] [∀ i, Fintype (E i)]
    (A : Matrix I (∀ i, D i) ℂ) (M : Fin n → ∀ j, Matrix (E j) (D j) ℂ)

def cloudSum : Matrix I (∀ i, E i) ℂ := fun r y =>
  ∑ k, ∑ x, (∏ j, M k j (y j) (x j)) * A r x

variable [Fintype I]
local notation "X" => times (rows D A) (cloudTag κ n)
local notation "Y" => rows E (cloudSum D E A M)

open Classical in
def cloudMap : ∀ i, (Y).site i → (X).site i → ℂ :=
  Option.rec (fun r u => if u.1 = r then 1 else 0) (fun j y u => M u.2 j y u.1)

theorem cloudSum_eq (y : (Y).Index) :
    (Y).val y = ∑ x, (∏ i, cloudMap D E A M i (y i) (x i)) * (X).val x := by
  classical
  let e : ((∀ j, D j) × (κ → Fin n)) × (I × Unit) ≃ (X).Index :=
    ((Equiv.prodComm _ _).trans (Equiv.prodCongr (Equiv.refl _)
      (Equiv.arrowProdEquivProdArrow κ D (fun _ => Fin n)).symm)).trans
        (Equiv.piOptionEquivProd (β:=(X).site)).symm
  let r : I := y none
  let l (x : ∀ j, D j) (j : κ) (k : Fin n) := M k j (y (some j)) (x j)
  rw [← e.sum_comp]
  simp only [Fintype.sum_prod_type, Fintype.sum_unique (ι:=Unit), Fintype.prod_option]
  change (∑ k, ∑ x, (∏ j, l x j k) * A r x) =
    ∑ x, ∑ t : κ → Fin n, ∑ i : I, ((if i = r then 1 else 0) * ∏ j, l x j (t j)) *
      (A i x * (diagonal n : Raw κ ℂ).val t)
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_mul, ← eval_diagonal n (l x), eval, Finset.sum_mul]
  exact Finset.sum_congr rfl fun t _ => by ring

end
end ZilberPink.Spectrum.Raw

/-!
## The cost of a sum of cloud operations

Bound a sum of products by bundling the operators with the aid
of one shared label. The bound is independent of hub distance
and of the alphabet and register sizes.
-/

namespace ZilberPink.Spectrum.Adelic.Evaluation
open NumberField Presentation Filter Operator Raw
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)
    (hd : ∀ a b, W (Config.pair a b) = dist a b)
    {κ I : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    [Fintype I]
    (h : κ → ℝ) (v : InfinitePlace K) (d : ℝ)
    (D E : κ → Type) [∀ j, Fintype (D j)] [∀ j, Fintype (E j)]

variable (A : Matrix I (∀ i, D i) ℂ) {n : ℕ} (hn : 0 < n)
    (M : Fin n → ∀ j, Matrix (E j) (D j) ℂ) (b : κ → ℝ)
    (hb : ∀ j, 0 < b j) (hm : ∀ k j, ComplexBound (M k j) (b j))
local notation "X" => rows D A
local notation "Y" => rows E (cloudSum D E A M)

def cloudCost (τ : ℝ) (h : κ → ℝ) (n : ℕ) (b : κ → ℝ) : ℝ :=
  ((∑ j, |h j|) + τ/2)*Real.log n + τ*Real.log (∏ j, Real.sqrt n*b j)

include hd hn hb hm

theorem complex_cloudSum (r : ℝ) :
    let p := U.complexPrice ht hw ((Placement.plane h).config r) v
    p Y ≤ p X * Real.exp (cloudCost τ h n b) := by
  classical
  let C := (Placement.plane h).config r
  let β : Option κ → ℝ := Option.rec 1 (fun j => Real.sqrt n * b j)
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hh j : 0 < β j := by
    cases j
    · exact zero_lt_one
    exact mul_pos (Real.sqrt_pos.mpr hp) (hb _)
  have hh' : 0 < ∏ j, Real.sqrt n * b j := Finset.prod_pos (fun j _ => hh (some j))
  have he j : ComplexBound (cloudMap D E A M j) (β j) := by
    cases j with
    | none => exact ComplexBound.hub_unit I
    | some j =>
      exact ComplexBound.bundle_sqrt (M:=fun k => M k j) (fun k => hm k j)
  have hs := U.complex_operators ht hw C v ((rows D A).times (cloudTag κ n)) Y (cloudMap D E A M) (cloudSum_eq D E A M)
    β (fun j => (hh j).le) he
  rw [U.complex_times,Fintype.prod_option,show β none = 1 from rfl,one_mul,mul_assoc] at hs
  refine hs.trans (mul_le_mul_of_nonneg_left ?_ (U.complex_nonneg ht hw C v X))
  unfold cloudCost
  rw [Real.exp_add,mul_comm _ (Real.log n),← Real.rpow_def_of_pos hp,
    mul_comm τ,← Real.rpow_def_of_pos hh']
  exact mul_le_mul_of_nonneg_right (U.complex_cloudTag ht hw hd h v n hn r)
    (Real.rpow_nonneg hh'.le _)

theorem rowTotal_cloudSum (ha : Full A) (hz : Full (cloudSum D E A M)) :
    U.rowTotal ht hw h v d E (cloudSum D E A M) ≤
      U.rowTotal ht hw h v d D A + (Fintype.card I:ℝ)*cloudCost τ h n b := by
  cases isEmpty_or_nonempty I
  · simp [U.rowTotal_empty]
  have hx := rows_ne_of_rank D A ha
  have hy := rows_ne_of_rank E _ hz
  have hl : U.hubVolume ht hw (Placement.plane h) v Y ≤
      U.hubVolume ht hw (Placement.plane h) v X + cloudCost τ h n b := by
    refine le_of_tendsto_of_tendsto (U.fullRank_limit ht hw hd h v Y hy ((rows_hubRank _ _).trans hz))
      ((U.fullRank_limit ht hw hd h v X hx ((rows_hubRank _ _).trans ha)).add_const _) ?_
    refine Eventually.of_forall fun r => ?_
    let C := (Placement.plane h).config r
    have hh := Real.log_le_log (U.complex_pos ht hw C v hy) (U.complex_cloudSum ht hw hd h v D E A hn M b hb hm r)
    rw [Real.log_mul (U.complex_pos ht hw C v hx).ne' (Real.exp_ne_zero _),Real.log_exp] at hh
    change Real.log (U.complexPrice ht hw C v Y) - (r+τ/2)*Real.log (Fintype.card I) ≤
      Real.log (U.complexPrice ht hw C v X) - (r+τ/2)*Real.log (Fintype.card I) + _
    linarith only [hh]
  unfold rowTotal total
  rw [show rowSize Y = rowSize X from rfl,show rowSize X = (Fintype.card I:ℝ) from rfl]
  linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (Fintype.card I))]

end
end ZilberPink.Spectrum.Adelic.Evaluation

/-!
## Vanishing cost of polynomially many cloud operations

In §§B1–B2 of OpenAI, *Adelic comparison for tensors and Hodge
filtrations*, the cloud shrinks as the scale grows. A common
bound on the operator norms may grow provided its logarithm
times the temperature tends to zero.
-/

namespace ZilberPink.Spectrum.Adelic.Evaluation
open Filter
open scoped Topology

theorem cloudCost_bounds {κ : Type} [Fintype κ] (h : κ → ℝ) {B τ b C : ℝ} {n d : ℕ}
    (hB : 2 ≤ B) (ht : 0 ≤ τ) (ht' : τ ≤ 1 / Real.sqrt B)
    (hh : ∑ j, |h j| ≤ C / Real.sqrt B) (hc : (Fintype.card κ : ℝ) ≤ C)
    (hn : 0 < n) (hn' : (n:ℝ) ≤ (B+1)^d) (hb : 1 ≤ b) :
    0 ≤ cloudCost τ h n (fun _ => b) ∧
      cloudCost τ h n (fun _ => b) ≤ (3*C+1)*d*(Real.log B / Real.sqrt B) + C*(τ*Real.log b) := by
  have hC : 0 ≤ C := (Nat.cast_nonneg _).trans hc
  have hn₀ : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hb₀ : 0 ≤ Real.log b := Real.log_nonneg hb
  have he : cloudCost τ h n (fun _ => b) =
      ((∑ j, |h j|) + ((Fintype.card κ:ℝ)+1)/2*τ)*Real.log n +
        (Fintype.card κ:ℝ)*(τ*Real.log b) := by
    rw [cloudCost,Finset.prod_const,Finset.card_univ,Real.log_pow,
      Real.log_mul (by positivity) (by positivity),Real.log_sqrt (by positivity)]
    ring
  rw [he]
  refine ⟨by positivity, ?_⟩
  have hl : Real.log n ≤ d*(2*Real.log B) := by
    have hp : B+1 ≤ B^2 := by nlinarith
    have hm := Real.log_le_log (Nat.cast_pos.mpr hn) (hn'.trans (pow_le_pow_left₀ (by positivity) hp d))
    simpa only [Real.log_pow, Nat.cast_ofNat] using hm
  calc
    _ ≤ (C / Real.sqrt B + (C+1)/2*(1 / Real.sqrt B))*(d*(2*Real.log B)) + C*(τ*Real.log b) := by
      gcongr
    _ = _ := by ring

theorem cloudCost_decay {α : Type*} {l : Filter α} {κ : α → Type} [∀ i, Fintype (κ i)]
    {B τ b : α → ℝ} {n : α → ℕ} {h : ∀ i, κ i → ℝ} {C : ℝ} {d : ℕ}
    (hB : Tendsto B l atTop) (hb : Tendsto (fun i => τ i * Real.log (b i)) l (𝓝 0))
    (H : ∀ᶠ i in l, 0 ≤ τ i ∧ τ i ≤ 1 / Real.sqrt (B i) ∧
      (∑ j, |h i j|) ≤ C / Real.sqrt (B i) ∧ (Fintype.card (κ i):ℝ) ≤ C ∧
      0 < n i ∧ (n i:ℝ) ≤ (B i+1)^d ∧ 1 ≤ b i) :
    Tendsto (fun i => cloudCost (τ i) (h i) (n i) (fun _ => b i)) l (𝓝 0) := by
  have hl : Tendsto (fun i => Real.log (B i) / Real.sqrt (B i)) l (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow, Function.comp_def] using
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero.comp hB
  have he := (hB.eventually (eventually_ge_atTop 2)).and H
  have hm := he.mono fun i ⟨hi,ht,ht',hh,hc,hn,hn',hb'⟩ =>
    cloudCost_bounds (h i) hi ht ht' hh hc hn hn' hb'
  refine squeeze_zero' (hm.mono fun _ hi => hi.1) (hm.mono fun _ hi => hi.2) ?_
  simpa only [mul_zero,add_zero] using (hl.const_mul ((3*C+1)*d)).add (hb.const_mul C)

end ZilberPink.Spectrum.Adelic.Evaluation
