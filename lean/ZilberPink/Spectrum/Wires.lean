import ZilberPink.Spectrum.Contraction
import Mathlib.Data.Fintype.EquivFin

/-!
# A binary label shared by two legs

On the other legs the array is concentrated at label zero.
The powers have the same description with bit strings
in place of bits.
-/

namespace ZilberPink.Spectrum
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

namespace Raw
open private sum_image from ZilberPink.Spectrum.Restriction
abbrev Bits (n : ℕ) := Fin n → Fin 2

def spread {α : Type} [Zero α] (p q : ι) (a : α) (i : ι) :=
  if i = p ∨ i = q then a else 0

def wire (p q : ι) : Raw ι K :=
  ⟨fun _ => Fin 2, fun x => if spread p q (x p) = x then 1 else 0⟩

theorem wire_power (p q : ι) (n : ℕ) (x : ι → Bits n) :
    ((wire p q : Raw ι K).power n).val x = if spread p q (x p) = x then 1 else 0 := by
  change (∏ j, if spread p q (x p j) = (fun i => x i j) then 1 else 0) = _
  rw [Fintype.prod_boole]
  have he (i : ι) (j : Fin n) : spread p q (x p) i j = spread p q (x p j) i := by
    unfold spread
    split <;> rfl
  have h : (∀ j, spread p q (x p j) = (fun i => x i j)) ↔ spread p q (x p) = x :=
    ⟨fun h => funext fun i => funext fun j => (he i j).trans (congrFun (h j) i),
      fun h j => funext fun i => (he i j).symm.trans (congrFun (congrFun h i) j)⟩
  simp only [h]

theorem eval_wire_power (p q : ι) (n : ℕ) (l : ι → Bits n → K) :
    ((wire p q : Raw ι K).power n).eval l = ∑ a, ∏ i, l i (spread p q a i) := by
  classical
  have h (x : ι → Bits n) : ((wire p q : Raw ι K).power n).val x =
      ∑ a, if spread p q a = x then 1 else 0 := by
    rw [wire_power]
    symm
    refine Fintype.sum_eq_single (x p) fun j hj => if_neg fun he => hj ?_
    simpa [spread] using congrFun he p
  let g : (ι → Bits n) → K := fun x => ∏ i, l i (x i)
  change ∑ x, g x * ((wire p q : Raw ι K).power n).val x = _
  simp_rw [h]
  rw [sum_image]
  simp only [mul_one]
  rfl

def fork (p q : ι) (n m : ℕ) : Raw (Option ι) K :=
  ((wire none (some p)).power n).times ((wire none (some q)).power m)

end Raw

namespace Tensor

def wire (p q : ι) : Tensor ι K := ofRaw (Raw.wire p q)

theorem one_le_wire (p q : ι) : 1 ≤ (wire p q : Tensor ι K) := by
  letI : Nonempty ι := ⟨p⟩
  apply bounded.one
  apply (nonzero_iff (Raw.wire p q)).mpr
  refine ⟨fun _ => (0:Fin 2), ?_⟩
  have h : Raw.spread p q (0:Fin 2) = fun _ => 0 := by funext; simp [Raw.spread]
  simp [Raw.wire, h]

theorem fork (p q : ι) (n m : ℕ) : ofRaw (Raw.fork (K := K) p q n m) =
    wire none (some p)^n * wire none (some q)^m := by
  rw [Raw.fork, times, power, power]
  rfl

end Tensor
end
end ZilberPink.Spectrum

/-!
## Routing a shared binary label

From two adjacent wires, keep equal labels at the common leg
and send the label to the outside endpoints.
-/

namespace ZilberPink.Spectrum
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

namespace Raw
open private sum_image from ZilberPink.Spectrum.Restriction
open private eval_left from ZilberPink.Spectrum.Restriction

private theorem wire_sum (p q : ι) (x : ι → Fin 2) :
    (wire p q : Raw ι K).val x = ∑ a, if spread p q a = x then 1 else 0 := by
  symm
  refine Fintype.sum_eq_single (x p) fun j hj => if_neg fun he => hj ?_
  simpa [spread] using congrFun he p

private theorem fold_wire (p q : ι) (g : (ι → Fin 2) → K) :
    ∑ x, g x * (wire p q : Raw ι K).val x = ∑ a, g (spread p q a) := by
  simp_rw [wire_sum]
  rw [sum_image]
  simp

theorem eval_wire (p q : ι) (l : ι → Fin 2 → K) :
    (wire p q : Raw ι K).eval l = ∑ a, ∏ i, l i (spread p q a i) :=
  fold_wire p q (fun x => ∏ i, l i (x i))

private theorem eval_adjacent (p q r : ι) (l : ι → Fin 2 × Fin 2 → K) :
    ((wire p q : Raw ι K).times (wire q r)).eval l =
      ∑ a, ∑ b, ∏ i, l i (spread p q a i, spread q r b i) := by
  rw [eval_left]
  let g (x : ι → Fin 2) := (wire q r : Raw ι K).eval (fun i b => l i (x i, b))
  change ∑ x, (wire p q : Raw ι K).val x * g x = _
  simp_rw [mul_comm ((wire p q : Raw ι K).val _)]
  refine (fold_wire p q g).trans ?_
  exact Finset.sum_congr rfl fun _ _ => eval_wire _ _ _

theorem wire_triangle (p q r : ι) :
    (wire p r : Raw ι K).Restr ((wire p q).times (wire q r)) := by
  classical
  let send (i : ι) (z : Fin 2 × Fin 2) := if i = p then z.1 else if i = r then z.2 else 0
  let l (i : ι) (a : Fin 2) (z : Fin 2 × Fin 2) : K :=
    (if i = q then (if z.1 = z.2 then 1 else 0) else 1) * (if send i z = a then 1 else 0)
  refine ⟨l, fun x => ?_⟩
  change ι → Fin 2 at x
  change _ = ((wire p q : Raw ι K).times (wire q r)).eval (fun i => l i (x i))
  rw [wire_sum, eval_adjacent]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hs (i) : send i (spread p q a i, spread q r a i) = spread p r a i := by
    by_cases hp : i = p
    · simp [send, spread, hp]
    by_cases hr : i = r
    · subst i; simp [send, spread, hp]
    simp [send, spread, hp, hr]
  rw [Fintype.sum_eq_single a]
  · unfold l
    rw [Finset.prod_mul_distrib]
    simp only [hs, Fintype.prod_boole, ← funext_iff]
    simp [spread]
  intro b hb
  apply Finset.prod_eq_zero (Finset.mem_univ q)
  simp [l, spread, Ne.symm hb]

private theorem wire_some (p q : ι) (x : Option ι → Fin 2) :
    (wire (some p) (some q) : Raw (Option ι) K).val x =
      (if x none = 0 then 1 else 0) * (wire p q).val (fun i => x (some i)) := by
  have he : spread (some p) (some q) (x (some p)) = x ↔
      x none = 0 ∧ spread p q (x (some p)) = fun i => x (some i) := by
    constructor
    · intro h
      exact ⟨by simpa [spread] using (congrFun h none).symm,
        funext fun i => by simpa [spread] using congrFun h (some i)⟩
    rintro ⟨h, h'⟩
    funext i
    cases i with
    | none => simp [spread, h]
    | some j => simpa [spread] using congrFun h' j
  simp only [wire, he, ite_and, ite_mul, one_mul, zero_mul]

theorem pad_wire (p q : ι) : (wire p q : Raw ι K).pad.Same (wire (some p) (some q)) := by
  classical
  let A := wire (K := K) p q
  constructor
  · let l : ∀ i, A.pad.site i → Fin 2 := Option.rec (fun _ => 0) (fun _ b => b)
    refine restr_of_val l fun x => ?_
    rw [wire_some]
    simp only [l, ↓reduceIte, one_mul]
    rfl
  let l : ∀ i, Fin 2 → A.pad.site i → K := Option.rec
    (fun a _ => if a = 0 then 1 else 0) (fun _ a b => if b = a then 1 else 0)
  refine ⟨l, fun x => ?_⟩
  change Option ι → Fin 2 at x
  change _ = A.pad.eval (fun i => l i (x i))
  rw [wire_some, eval_split]
  let B := A.pad.contract (l none (x none))
  have hh := B.eval_delta (fun i => x (some i))
  refine Eq.trans ?_ hh.symm
  change _ = ∑ _ : Unit, (if x none = 0 then 1 else 0) * A.val (fun i => x (some i))
  rw [Fintype.sum_unique]

end Raw

namespace Tensor
open Raw (spread)

theorem pad_wire (p q : ι) : pad (wire p q : Tensor ι K) = wire (some p) (some q) :=
  eq_iff.mpr (Raw.pad_wire p q)

theorem wire_triangle (p q r : ι) :
    (wire p r : Tensor ι K) ≤ wire p q * wire q r := Raw.wire_triangle p q r

theorem wire_symm (p q : ι) : (wire p q : Tensor ι K) = wire q p := by
  apply eq_iff.mpr
  refine Raw.same_of_eval (fun _ => Equiv.refl _) fun l => ?_
  change (Raw.wire p q : Raw ι K).eval l = (Raw.wire q p : Raw ι K).eval l
  rw [Raw.eval_wire, Raw.eval_wire]
  simp only [spread, or_comm]

theorem wire_self (p : ι) : (wire p p : Tensor ι K) = 1 := by
  apply le_antisymm _ (one_le_wire p p)
  change (Raw.wire p p : Raw ι K).Restr Raw.one
  refine ⟨fun i (a : Fin 2) _ => if i = p ∨ a = 0 then 1 else 0, fun x => ?_⟩
  change ι → Fin 2 at x
  change (if spread p p (x p) = x then 1 else 0) =
    (Raw.one : Raw ι K).eval (fun i _ => if i = p ∨ x i = 0 then 1 else 0)
  rw [Raw.eval_one, Fintype.prod_boole]
  have he (i) : spread p p (x p) i = x i ↔ i = p ∨ x i = 0 := by
    by_cases hi : i = p <;> simp [spread, hi, eq_comm]
  simp only [funext_iff, he]

end Tensor
end
end ZilberPink.Spectrum

/-!
## Contraction of two bundles joined at a new leg

The covector at the new leg becomes a rectangular matrix at
the two original legs. The shorter bundle suffices to transmit
all its coefficients. With equal lengths the identity matrix
realizes a shared label.
-/

namespace ZilberPink.Spectrum.Raw
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

omit [Fintype ι] in
private theorem spread_some {α : Type} [Zero α] (p : ι) (x : Option ι → α) :
    spread none (some p) (x none) = x ↔ x none = x (some p) ∧ ∀ i ≠ p, x (some i) = 0 := by
  constructor
  · intro h
    exact ⟨by simpa [spread] using congrFun h (some p),
      fun i hi => by simpa [spread, hi] using (congrFun h (some i)).symm⟩
  · rintro ⟨he, h⟩
    funext i
    cases i with
    | none => simp [spread]
    | some i =>
      by_cases hi : i = p
      · simp [spread, hi, he]
      · simp [spread, hi, h i hi]

private def allowed {α β : Type} [Zero α] [Zero β] (p q i : ι) (z : α × β) : Prop :=
  (i ≠ p → z.1 = 0) ∧ (i ≠ q → z.2 = 0)

open Classical in
private theorem fork_val (p q : ι) (n m : ℕ) (x : Option ι → Bits n × Bits m) :
    (fork (K := K) p q n m).val x = if x none = ((x (some p)).1, (x (some q)).2) ∧
      ∀ i, allowed p q i (x (some i)) then 1 else 0 := by
  change ((wire none (some p) : Raw _ K).power _).val (fun i => (x i).1) *
    ((wire none (some q) : Raw _ K).power _).val (fun i => (x i).2) = _
  rw [wire_power, wire_power, ite_mul, one_mul, zero_mul, ←ite_and]
  simp only [spread_some p (fun i => (x i).1), spread_some q (fun i => (x i).2),
    Prod.ext_iff, allowed, forall_and]
  congr 1
  exact propext and_and_and_comm

open Classical in
private theorem contract_val (p q : ι) (n m : ℕ) (w : Bits n × Bits m → K)
    (x : ι → Bits n × Bits m) :
    ((fork p q n m).contract w).val x =
      if ∀ i, allowed p q i (x i) then w ((x p).1, (x q).2) else 0 := by
  change ∑ a, w a * (fork p q n m).val (Option.rec a x) = _
  simp only [fork_val, ite_and, mul_ite, mul_one, mul_zero]
  simp

private theorem rectangle {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [Nonempty α] [Nonempty β] (w : α × β → K)
    (hr : Fintype.card α ≤ Fintype.card γ ∨ Fintype.card β ≤ Fintype.card γ) :
    ∃ (f : γ → α → K) (g : γ → β → K), ∀ a b, w (a, b) = ∑ c, f c a * g c b := by
  classical
  rcases hr with hl | hr
  · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hl
    refine ⟨fun c a => if c = e a then 1 else 0, fun c b => w (Function.invFun e c, b), ?_⟩
    intro a b
    simp [Function.leftInverse_invFun e.injective a]
  · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hr
    refine ⟨fun c a => w (a, Function.invFun e c), fun c b => if c = e b then 1 else 0, ?_⟩
    intro a b
    simp [Function.leftInverse_invFun e.injective b]

private theorem bits_card {n m : ℕ} (h : n ≤ m) : Fintype.card (Bits n) ≤ Fintype.card (Bits m) := by
  simp only [Bits, Fintype.card_fun, Fintype.card_fin]
  exact Nat.pow_le_pow_right (by decide) h

theorem contract_fork {p q : ι} (_h : p ≠ q) {n m l : ℕ} (hl : n ≤ l ∨ m ≤ l)
    (w : (fork (K := K) p q n m).site none → K) :
    ((fork p q n m).contract w).Restr ((wire p q).power l) := by
  classical
  change Bits n × Bits m → K at w
  obtain ⟨f, g, h⟩ := rectangle (γ := Bits l) w (hl.imp bits_card bits_card)
  let M (i : ι) (z : Bits n × Bits m) (a : Bits l) : K :=
    (if allowed p q i z then 1 else 0) *
      ((if i = p then f a z.1 else 1) * (if i = q then g a z.2 else 1))
  refine ⟨M, fun x => ?_⟩
  change ι → Bits n × Bits m at x
  change _ = ((wire p q).power l).eval (fun i => M i (x i))
  rw [contract_val, eval_wire_power]
  have hM (a : Bits l) : ∏ i, M i (x i) (spread p q a i) =
      (if ∀ i, allowed p q i (x i) then 1 else 0) * (f a (x p).1 * g a (x q).2) := by
    unfold M
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Fintype.prod_boole]
    simp [spread]
  simp_rw [hM]
  rw [← Finset.mul_sum, ← h]
  simp

theorem fork_equal {p q : ι} (h : p ≠ q) (n : ℕ) :
    ∃ w : (fork (K := K) p q n n).site none → K,
      ((wire p q).power n).Restr ((fork p q n n).contract w) := by
  classical
  let w : Bits n × Bits n → K := fun z => if z.1 = z.2 then 1 else 0
  let r (i : ι) (a : Bits n) : Bits n × Bits n :=
    (if i = q then 0 else a, if i = p then 0 else a)
  refine ⟨w, restr_of_val r fun x => ?_⟩
  change ι → Bits n at x
  have he : spread p q (x p) = x ↔ (∀ i, allowed p q i (r i (x i))) ∧ x p = x q := by
    constructor
    · intro hx
      refine ⟨fun i => ?_, by simpa [spread] using congrFun hx q⟩
      by_cases hi : i = p
      · simp [allowed, r, hi]
      by_cases hj : i = q
      · simp [allowed, r, hj]
      rw [← congrFun hx i]
      simp [allowed, r, spread, hi, hj]
    · rintro ⟨ha, he⟩
      funext i
      by_cases hi : i = p
      · simp [spread, hi]
      by_cases hj : i = q
      · simp [spread, hj, he]
      simpa [spread, r, hi, hj] using ((ha i).1 hi).symm
  rw [wire_power, contract_val]
  simp [he, ite_and, w, r, h, h.symm]

end
end ZilberPink.Spectrum.Raw

/-!
## Order bounds for one-leg contractions

A lower bound is witnessed by a single covector. An upper bound
applies to every covector. Both bounds pass to direct sums and
to products by a tensor trivial on the extra leg.
-/

namespace ZilberPink.Spectrum.Tensor
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
local notation "T" => Tensor ι K
local notation "U" => Tensor (Option ι) K
local notation "R" => Raw (Option ι) K

def Hits (x : U) (a : T) : Prop :=
  ∃ X : R, ∃ w : X.site none → K, ofRaw X = x ∧ a ≤ ofRaw (X.contract w)

def Covers (x : U) (b : T) : Prop := ∀ a, Hits x a → a ≤ b

variable {x y : Tensor (Option ι) K} {a b : Tensor ι K}

theorem hits_mk {X : R} : Hits (ofRaw X) a ↔ ∃ w, a ≤ ofRaw (X.contract w) := by
  constructor
  · rintro ⟨Y, u, he, ha⟩
    obtain ⟨w, hw⟩ := (eq_iff.mp he).1.contract u
    exact ⟨w, ha.trans (restricts.mpr hw)⟩
  rintro ⟨w, hw⟩
  exact ⟨X, w, rfl, hw⟩

theorem covers_mk {X : R} : Covers (ofRaw X) b ↔ ∀ w, ofRaw (X.contract w) ≤ b := by
  constructor
  · exact fun h w => h _ ⟨X, w, rfl, le_rfl⟩
  intro h a ha
  obtain ⟨w, hw⟩ := hits_mk.mp ha
  exact hw.trans (h w)

theorem Hits.mono (h : Hits x a) (hxy : x ≤ y) : Hits y a := by
  obtain ⟨X, u, rfl, hu⟩ := h
  revert hxy
  refine Quotient.inductionOn y fun Y hxy => ?_
  obtain ⟨w, hw⟩ := (restricts.mp hxy).contract u
  exact ⟨Y, w, rfl, hu.trans (restricts.mpr hw)⟩

variable [Nonempty ι]

theorem Hits.zero : Hits (0 : U) 0 :=
  ⟨Raw.zero, fun _ => 0, rfl, bounded.zero _⟩

theorem Covers.zero : Covers (0 : U) 0 := by
  change Covers (ofRaw (Raw.zero : R)) 0
  refine covers_mk.mpr fun w => ?_
  rw [← Tensor.zero]
  exact restricts.mpr ((((Raw.zero : R).contract w).zero_iff.mpr (fun _ => by simp [Raw.contract, Raw.zero])).1)

theorem Hits.add (h : Hits x a) (k : Hits y b) : Hits (x+y) (a+b) := by
  obtain ⟨X, u, rfl, hu⟩ := h
  obtain ⟨Y, v, rfl, hv⟩ := k
  refine ⟨X.plus Y, Sum.elim u v, rfl, ?_⟩
  rw [eq_iff.mpr (X.contract_plus Y _), plus]
  exact bounded.add₂ hu hv

theorem Covers.add (h : Covers x a) (k : Covers y b) : Covers (x+y) (a+b) := by
  revert h k
  refine Quotient.inductionOn₂ x y fun X Y h k => ?_
  change Covers (ofRaw (X.plus Y)) (a+b)
  refine covers_mk.mpr fun w => ?_
  rw [eq_iff.mpr (X.contract_plus Y _), plus]
  exact bounded.add₂ (covers_mk.mp h _) (covers_mk.mp k _)

theorem Hits.pad_mul (h : Hits x a) (z : T) : Hits (pad z * x) (z * a) := by
  obtain ⟨X, w, rfl, hw⟩ := h
  refine Quotient.inductionOn z fun Z => ?_
  obtain ⟨v, hv⟩ := Z.exists_contract_pad_times X w
  refine ⟨Z.pad.times X, v, rfl, ?_⟩
  rw [eq_iff.mpr hv, times]
  exact bounded.mul₂ le_rfl hw

theorem Covers.pad_mul (h : Covers x a) (z : T) : Covers (pad z * x) (z * a) := by
  revert h
  refine Quotient.inductionOn₂ z x fun Z X h => ?_
  change Covers (ofRaw (Z.pad.times X)) (ofRaw Z * a)
  refine covers_mk.mpr fun w => ?_
  rw [eq_iff.mpr (Z.contract_pad_times X w), times]
  exact bounded.mul₂ le_rfl (covers_mk.mp h _)

variable {p q : ι}

theorem Covers.monomial (h : p ≠ q) (z : T) (t : ℕ × ℕ) (l r : ℕ) :
    Covers (pad z * (wire none (some p)^(t.1+t.2))^l * (wire none (some q)^(t.1+t.2))^r)
      (z * wire p q^(t.1*l+t.2*r)) := by
  have hl : (t.1+t.2)*l ≤ t.1*l+t.2*r ∨ (t.1+t.2)*r ≤ t.1*l+t.2*r := by
    rcases le_total l r with hl | hr
    · left
      rw [add_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left t.2 hl) _
    right
    rw [add_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left t.1 hr) _
  rw [mul_assoc, ← pow_mul, ← pow_mul, ← fork]
  apply Covers.pad_mul
  refine covers_mk.mpr fun w => ?_
  rw [wire, ← power]
  exact restricts.mpr (Raw.contract_fork h hl w)

theorem Hits.balanced (h : p ≠ q) (z : T) (t : ℕ × ℕ) (l : ℕ) :
    Hits (pad z * (wire none (some p)^(t.1+t.2))^l * (wire none (some q)^(t.1+t.2))^l)
      (z * wire p q^(t.1*l+t.2*l)) := by
  rw [mul_assoc, ← pow_mul, ← pow_mul, ← fork, ← add_mul]
  apply Hits.pad_mul
  obtain ⟨w, hw⟩ := Raw.fork_equal (K := K) h ((t.1+t.2)*l)
  rw [wire, ← power]
  exact hits_mk.mpr ⟨w, restricts.mpr hw⟩

end
end ZilberPink.Spectrum.Tensor
