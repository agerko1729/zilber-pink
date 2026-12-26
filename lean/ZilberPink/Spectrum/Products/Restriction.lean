import Mathlib.Tactic
import ZilberPink.Spectrum.Products.Transfer

/-!
# Supplying the transfer kernel

Use the opposite register and a binary flag carried only by the
cloud. Each cloud point reads a letter of the register and checks
its own sector. The right hub matches the two row labels locally.
See §B4 of OpenAI, *Adelic comparison for tensors and Hodge
filtrations*.
-/

namespace ZilberPink.Spectrum.Complement
open Adelic.Operator Tensor
noncomputable section
open Classical

private theorem select_if {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]
    (A B : Raw ι K) (f : ∀ i, A.site i → B.site i) (p : ∀ i, A.site i → Prop)
    (h : ∀ z, A.val z = if ∀ i, p i (z i) then B.val (fun i => f i (z i)) else 0) :
    A.Restr B := by
  refine ⟨fun i x y => if p i x then if y = f i x then 1 else 0 else 0, fun z => ?_⟩
  rw [h]
  by_cases hp : ∀ i, p i (z i)
  · rw [if_pos hp]
    simp only [hp, ↓reduceIte]
    exact (B.eval_delta _).symm
  simp only [Fintype.prod_ite_zero, if_neg hp, zero_mul, Finset.sum_const_zero]

private def readLetter {D E : Type} (d : D) : (Unit ⊕ (E × D)) × (D ⊕ E) → D × Bool
  | (.inl _, .inl x) => (x,false)
  | (.inr (_,x), _) => (x,true)
  | _ => (d,false)

private def allowed {D E : Type} : (Unit ⊕ (E × D)) × (D ⊕ E) → Prop
  | (.inl _, .inl _) => True
  | (.inr (z,_), .inr v) => z = v
  | _ => False

private theorem read_first {D E : Type} (d t : D) (y : Unit ⊕ (E × D)) (x : D ⊕ E) :
    allowed (y,x) ∧ readLetter d (y,x) = (t,false) ↔ y = .inl () ∧ x = .inl t := by
  rcases y with ⟨⟩|⟨z,s⟩ <;> cases x <;> simp [allowed,readLetter]

private theorem read_extra {D E : Type} (d t : D) (y : Unit ⊕ (E × D)) (x : D ⊕ E) :
    allowed (y,x) ∧ readLetter d (y,x) = (t,true) ↔ ∃ v, y = .inr (v,t) ∧ x = .inr v := by
  rcases y with ⟨⟩|⟨z,s⟩ <;> cases x <;> simp [allowed,readLetter,eq_comm,and_comm]

variable {κ R L : Type} {D E : κ → Type} {K A : Type*} [Field K]

def cloudFlag (κ : Type) (b : K) : Raw (Site κ) K :=
  box (fun _ : κ => Bool) (fun (_ _ : Unit) z =>
    if ∀ j, z j = false then 1 else if ∀ j, z j = true then b else 0)

private theorem transfer_read (u : L ↪ ∀ j, D j) (b : K) (d : ∀ j, D j)
    (y : Index R L (Output D E)) (x : Index R Unit (Input D E)) :
    let z j := (y (some (some j)),x (some (some j)))
    let p j := readLetter (d j) (z j)
    transfer u b y x = if x none = y none ∧ (∀ j, allowed (z j)) then
      (if (fun j => (p j).1) = u (y (some none)) then 1 else 0) *
        (if ∀ j, (p j).2 = false then 1 else if ∀ j, (p j).2 = true then b else 0)
      else 0 := by
  intro z p
  let B := x none = y none ∧ ∀ j, allowed (z j)
  let H := (fun j => (p j).1) = u (y (some none))
  let T (s : Bool) := ∀ j, (p j).2 = s
  have h (s : Bool) : B ∧ H ∧ T s ↔ x none = y none ∧
      ∀ j, allowed (z j) ∧ p j = (u (y (some none)) j,s) := by
    simp only [B,H,T,funext_iff,Prod.ext_iff,forall_and,and_assoc]
  have h₁ : B ∧ H ∧ T false ↔ y = sent (y none) (y (some none)) ∧
      x = first (y none) (u (y (some none))) := by
    rw [h]
    simp only [p,z,read_first,sent,first,pack,funext_iff,Option.forall,forall_and]
    tauto
  have h₂ : B ∧ H ∧ T true ↔ ∃ v, y = append (y none) (y (some none)) v (u (y (some none))) ∧
      x = extra (y none) v := by
    rw [h]
    simp only [p,z,read_extra,append,extra,pack,funext_iff,Option.forall]
    constructor
    · rintro ⟨hr,hv⟩
      choose v hy hx using hv
      exact ⟨v,⟨trivial,trivial,hy⟩,hr,trivial,hx⟩
    rintro ⟨v,⟨_,_,hy⟩,hr,_,hx⟩
    exact ⟨hr,fun j => ⟨v j,hy j,hx j⟩⟩
  unfold transfer
  simp only [← h₁,← h₂]
  change _ = if B then (if H then 1 else 0) * (if T false then 1 else if T true then b else 0) else 0
  by_cases hb : B <;> by_cases hh : H <;> simp [hb,hh]

variable [Fintype κ] [DecidableEq κ] [Fintype R] [Fintype L]
    [∀ j, Fintype (D j)] [∀ j, Fintype (E j)]
    (u : L ↪ ∀ j, D j) (b : K)
    (X : R → Unit → (∀ j, Input D E j) → A) (Y : R → L → (∀ j, Output D E j) → A)
local notation "M" => kernel (box (Input D E) X) (box (Output D E) Y) (transfer u b)

theorem transfer_restr : (M).Restr ((resource u).pad.times (cloudFlag κ b)) := by
  rcases isEmpty_or_nonempty L with hl|hl
  · haveI := hl
    exact ⟨fun _ _ _ => 0,fun z => isEmptyElim (show L from (z (some none)).1)⟩
  obtain ⟨l⟩ := hl
  let Q := (resource u).pad.times (cloudFlag κ b)
  let f : ∀ i, (M).site i → Q.site i := Option.rec (fun _ => ((),()))
    (Option.rec (fun z => (z.1,())) (fun j => readLetter (u l j)))
  let p : ∀ i, (M).site i → Prop := Option.rec (fun z => z.2 = z.1)
    (Option.rec (fun _ => True) (fun _ => allowed))
  refine select_if _ _ f p fun z => ?_
  simp only [Option.forall,p,true_and]
  convert transfer_read u b (u l) (fun i => (z i).1) (fun i => (z i).2) using 1
  congr!

variable [Nonempty κ] [NumberField K] {W : Config ℂ → ℝ} (F : ModularFamily K W)
    (hw : ∀ C, 0 ≤ W C) (hd : ∀ x y, W (Config.pair x y) = dist x y)
    (h : κ → ℝ) (a : ℝ)

include hw hd in
private theorem flag_price :
    F.prices (Config.of (sites h a)) (ofRaw (cloudFlag κ b)) ≤ (∑ j, |h j|)*Real.log 2 := by
  have hb := F.transport hw (cloudFlag κ b) (sites h a) (fun _ => 0)
  rw [F.coincident hd,sub_zero] at hb
  refine (le_of_abs_le hb).trans_eq ?_
  simp only [hd,Fintype.sum_option]
  change dist (a:ℂ) 0 * Real.log (Fintype.card Unit) +
    (dist ((-a:ℝ):ℂ) 0 * Real.log (Fintype.card Unit) +
      ∑ j, dist (⟨0,h j⟩:ℂ) 0 * Real.log (Fintype.card Bool)) = _
  have he (j) : (⟨0,h j⟩:ℂ) = (h j:ℂ) * Complex.I := by apply Complex.ext <;> simp
  simp [he,dist_zero_right,Finset.sum_mul]

include hw hd in
open private log_mul_le from ZilberPink.Spectrum.Transport in
theorem transfer_price :
    F.prices (Config.of (sites h a)) (ofRaw M) ≤
      F.prices ((Placement.plane h).config (-a)) (ofRaw (resource u)) + (∑ j, |h j|)*Real.log 2 := by
  let C := Config.of (sites h a)
  let Q := resource (K:=K) u
  have hc : F.prices ((Placement.plane h).config (-a)) (ofRaw Q) =
      F.prices C (ofRaw Q.pad) := by
    have he := F.compatible ((Placement.plane h).config (-a)) C some rfl (ofRaw Q)
    rwa [place_some] at he
  have hm : MonotoneMap (· ≤ ·) (F.eval C) := fun _ _ h => F.mono C _ _ (blocked_of_le h)
  have hp := (log_mono (F.eval C) hm (restricts.mpr (transfer_restr u b X Y))).trans
    (log_mul_le (F.eval C) hm (ofRaw Q.pad) (ofRaw (cloudFlag κ b)))
  rw [hc]
  exact ((mul_le_mul_of_nonneg_left hp (hw C)).trans_eq (mul_add ..)).trans
    (add_le_add le_rfl (flag_price b F hw hd h a))

end
end ZilberPink.Spectrum.Complement

/-!
## A rational normalization for the auxiliary sector

Rounding the square root up keeps the transfer contractive and
loses at most log 2 in the logarithm of the coefficient.
-/

namespace ZilberPink.Spectrum.Complement
open NumberField

theorem transfer_scalar {K : Type*} [Field K] (v : InfinitePlace K) {D : ℕ} (hD : 1 ≤ D) :
    ∃ b : K, 0 < ‖v.embedding b‖ ∧ ‖v.embedding b‖^2 * D ≤ 1 ∧
      -Real.log D / 2 - Real.log 2 ≤ Real.log ‖v.embedding b‖ := by
  let n := ⌈Real.sqrt (D:ℝ)⌉₊
  have hs : 1 ≤ Real.sqrt (D:ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ D by exact_mod_cast hD)
  have hl : Real.sqrt (D:ℝ) ≤ n := Nat.le_ceil _
  have hn : 0 < (n:ℝ) := zero_lt_one.trans_le (hs.trans hl)
  have hu : (n:ℝ) ≤ 2 * Real.sqrt D :=
    (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le.trans (by linarith)
  refine ⟨(n:K)⁻¹, ?_⟩
  rw [map_inv₀, map_natCast, norm_inv, Complex.norm_natCast]
  refine ⟨inv_pos.mpr hn, ?_, ?_⟩
  · rw [inv_pow, inv_mul_le_iff₀ (sq_pos_of_pos hn), mul_one]
    exact (Real.sqrt_le_iff.mp hl).2
  have hh := Real.log_le_log hn hu
  rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le hs).ne', Real.log_sqrt (by positivity)] at hh
  rw [Real.log_inv]
  linarith

end ZilberPink.Spectrum.Complement
