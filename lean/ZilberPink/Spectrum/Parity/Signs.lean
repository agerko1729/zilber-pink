import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import ZilberPink.Spectrum.Parity.Sweep
import Mathlib.Algebra.BigOperators.Pi
import ZilberPink.Spectrum.Gathering.Records

/-!
# A second moment for parity checks

For the archimedean estimate in §A8 of OpenAI's *Adelic comparison
for tensors and Hodge filtrations*, randomize the signs of the
internal bits and the right-hand side of the checks. Orthogonality
cancels the off-diagonal terms. Every assignment of the bits passes
exactly one right-hand side, with no rank condition on the checks.
-/

namespace ZilberPink.Spectrum.Parity
open scoped ComplexConjugate
noncomputable section

abbrev bits (A : Type*) := A → ZMod 2

variable {A B C D K M : Type*} [Fintype A]

def paritySign (K : Type*) [Field K] (sign x : bits A) : K :=
  ∏ i, if sign i ≠ 0 ∧ x i ≠ 0 then (-1:K) else 1

variable [Field K] [Field M]

theorem map_paritySign (σ : K →+* M) (sign x : bits A) :
    σ (paritySign K sign x) = paritySign M sign x := by
  simp [paritySign, apply_ite]

theorem paritySign_sq (K : Type*) [Field K] (sign x : bits A) :
    (paritySign K sign x)^2 = 1 := by
  simp [paritySign, ← Finset.prod_pow]

variable [DecidableEq A] [Fintype C]

/-- Aggregate the signed input at a prescribed check value.
The spectator `d` does not affect either choice. -/
def G (L : bits A × bits B → bits C) (F : D → bits A → K)
    (sign : bits A) (flip : bits C) (d : D) (y : bits B) : K :=
  ∑ x, if L (x,y) = flip then paritySign K sign x * F d x else 0

theorem map_G (σ : K →+* M) (L : bits A × bits B → bits C) (F : D → bits A → K)
    (sign : bits A) (flip : bits C) (d : D) (y : bits B) :
    σ (G L F sign flip d y) = G L (fun d x => σ (F d x)) sign flip d y := by
  simp only [G, map_sum, apply_ite, map_mul, map_paritySign, map_zero]

private theorem cancel_bit (a b : ZMod 2) (h : a ≠ b) :
    ∑ u : ZMod 2, (if u ≠ 0 ∧ a ≠ 0 then (-1:ℂ) else 1) *
      (if u ≠ 0 ∧ b ≠ 0 then (-1:ℂ) else 1) = 0 := by
  have ht : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rw [show (Finset.univ : Finset (ZMod 2)) = {0,1} by decide]
  rcases ht a with rfl | rfl <;> rcases ht b with rfl | rfl <;> simp_all

private theorem orthogonal {x y : bits A} (h : x ≠ y) :
    ∑ s, paritySign ℂ s x * paritySign ℂ s y = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  let c (i : A) (u : ZMod 2) := (if u ≠ 0 ∧ x i ≠ 0 then (-1:ℂ) else 1) *
    (if u ≠ 0 ∧ y i ≠ 0 then (-1:ℂ) else 1)
  simp only [paritySign, ← Finset.prod_mul_distrib]
  change (∑ s : bits A, ∏ j, c j (s j)) = 0
  rw [← Fintype.prod_sum c]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (cancel_bit _ _ hi)

/-- The unnormalized Parseval identity for all internal signs. -/
theorem sign_parseval (z : bits A → ℂ) :
    ∑ s, ‖∑ x, paritySign ℂ s x * z x‖^2 = Fintype.card (bits A) * ∑ x, ‖z x‖^2 := by
  let v s x := paritySign ℂ s x * z x
  have he (x y : bits A) :
      ∑ s, v s x * conj (v s y) = if x = y then (Fintype.card (bits A):ℂ) * (z x * conj (z x)) else 0 := by
    have h (s : bits A) : v s x * conj (v s y) =
        (paritySign ℂ s x * paritySign ℂ s y) * (z x * conj (z y)) := by
      simp only [v, map_mul, map_paritySign]
      ring
    simp_rw [h]
    rw [← Finset.sum_mul]
    by_cases hxy : x = y
    · subst y
      simp [← pow_two, paritySign_sq]
    · rw [orthogonal hxy, zero_mul, if_neg hxy]
  change ∑ s, ‖∑ x, v s x‖^2 = _
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
    ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp only [he, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

variable [DecidableEq C] (L : bits A × bits B → bits C) (F : D → bits A → ℂ)

private theorem point_moment (d : D) (y : bits B) :
    ∑ r, ∑ s, ‖G L F s r d y‖^2 = Fintype.card (bits A) * ∑ x, ‖F d x‖^2 := by
  have h (r : bits C) :
      ∑ s, ‖G L F s r d y‖^2 =
        Fintype.card (bits A) * ∑ x, if L (x,y) = r then ‖F d x‖^2 else 0 := by
    simpa only [G, mul_ite, mul_zero, apply_ite, norm_zero, ite_pow, zero_pow (by decide : 2 ≠ 0)] using
      sign_parseval (fun x => if L (x,y) = r then F d x else 0)
  simp_rw [h]
  rw [← Finset.mul_sum,Finset.sum_comm]
  simp

variable [Fintype B] [DecidableEq B] [Fintype D]

/-- Sum of the squared output norms over all right-hand sides and signs. -/
theorem sum_moment :
    ∑ r, ∑ s, ∑ d, ∑ y, ‖G L F s r d y‖^2 =
      (2:ℝ)^Fintype.card A * 2^Fintype.card B * ∑ d, ∑ x, ‖F d x‖^2 := by
  let H (p : bits C × bits A) (q : D × bits B) := ‖G L F p.2 p.1 q.1 q.2‖^2
  have h : ∑ p, ∑ q, H p q = ∑ q, ∑ p, H p q := Finset.sum_comm
  simp only [Fintype.sum_prod_type, H] at h
  rw [h]
  simp only [point_moment,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,
    bits,Fintype.card_fun,ZMod.card,Nat.cast_pow,Nat.cast_ofNat]
  ring

/-- A common sign vector and right-hand side control the
squared norm summed over every spectator and external bit string. -/
theorem second_moment :
    ∃ (sign : bits A) (flip : bits C), ∑ d, ∑ y, ‖G L F sign flip d y‖^2 ≤
      (2:ℝ)^Fintype.card B / 2^Fintype.card C * ∑ d, ∑ x, ‖F d x‖^2 := by
  let Q := (2:ℝ)^Fintype.card B / 2^Fintype.card C * ∑ d, ∑ x, ‖F d x‖^2
  by_contra! h
  have hlt : ∑ _r : bits C, ∑ _s : bits A, Q < ∑ r, ∑ s, ∑ d, ∑ y, ‖G L F s r d y‖^2 :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun r _ =>
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun s _ => h s r
  rw [sum_moment] at hlt
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,bits,Fintype.card_fun,ZMod.card,
    Nat.cast_pow,Nat.cast_ofNat] at hlt
  apply hlt.ne
  unfold Q
  field_simp

end
end ZilberPink.Spectrum.Parity

/-!
## Local corrections for a parity network

In §A8 of OpenAI, *Adelic comparison for tensors and Hodge
filtrations*, flips change the right-hand sides of the checks.
Translating by one solution restores the homogeneous equations.
Any sign on internal ports then becomes a constant sign times
a product of signs on external bits.
-/

namespace ZilberPink.Spectrum.Parity
noncomputable section
variable {C O S : Type} (e : S → O → C) [Fintype S]

def affineEquiv {r : C → ZMod 2} (p₀ : State e) (h₀ : rhs e p₀ = r) :
    Solution e 0 ≃ Solution e r where
  toFun p := ⟨p.val + p₀, by rw [rhs_add, p.property, h₀, zero_add]⟩
  invFun p := ⟨p.val - p₀, by
    have h := rhs_add e (p.val - p₀) p₀
    rw [sub_add_cancel, p.property, h₀] at h
    exact add_eq_right.mp h.symm⟩
  left_inv p := Subtype.ext (add_sub_cancel_right _ _)
  right_inv p := Subtype.ext (sub_add_cancel _ _)

@[simp] theorem affineEquiv_val {r : C → ZMod 2} (p₀ : State e) (h₀ : rhs e p₀ = r)
    (p : Solution e 0) : (affineEquiv e p₀ h₀ p).val = p.val + p₀ := rfl

private theorem bit_cases (u : ZMod 2) : u = 0 ∨ u = 1 :=
  (show ∀ v : ZMod 2, v = 0 ∨ v = 1 by decide) u

section
variable (K : Type*) [Field K]

def bitSign (u : ZMod 2) : K := if u = 0 then 1 else -1

theorem bitSign_add (u v : ZMod 2) : bitSign K (u+v) = bitSign K u * bitSign K v := by
  rcases bit_cases u with rfl | rfl <;> rcases bit_cases v with rfl | rfl <;>
    simp [bitSign,show (1:ZMod 2)+1 = 0 by decide]

theorem bitSign_sq (u : ZMod 2) : (bitSign K u)^2 = 1 := by simp [bitSign]

theorem paritySign_eq {A : Type*} [Fintype A] (s x : bits A) :
    paritySign K s x = bitSign K (∑ j, s j * x j) := by
  classical
  have h (t : Finset A) : ∏ j ∈ t, bitSign K (s j * x j) = bitSign K (∑ j ∈ t, s j * x j) := by
    induction t using Finset.induction with
    | empty => simp [bitSign]
    | insert j t hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, bitSign_add]
  rw [← h, paritySign]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases bit_cases (s j) with hs | hs <;> rcases bit_cases (x j) with hx | hx <;> simp [bitSign,hs,hx]

theorem paritySign_affine {A B : Type*} [Fintype A] [Fintype B]
    {s x : bits A} {a y : bits B} {b : ZMod 2} (h : ∑ v, s v * x v = b + ∑ u, a u * y u) :
    paritySign K s x = bitSign K b * paritySign K a y := by
  rw [paritySign_eq, paritySign_eq, h, bitSign_add]

end

private theorem coefficients {A : Type*} [Fintype A] (f : (A → ZMod 2) →+ ZMod 2) :
    ∃ a : A → ZMod 2, ∀ x, f x = ∑ j, a j * x j := by
  classical
  refine ⟨fun j => f (Pi.single j 1),fun x => ?_⟩
  conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases bit_cases (x j) with h | h <;> simp [h]

variable [Fintype C] [Fintype O] [DecidableEq C] [DecidableEq S]
    (he : ∀ j, Function.Injective (e j)) (i : S)
    (rank : C → ℕ) (hdec : ∀ o j, j ≠ i → rank (e j o) < rank (e i o))
include he hdec

/-- Extend the decoder to arbitrary external words by ignoring the
outgoing bits. Uniqueness in the sweep makes the extension additive. -/
private theorem decoder :
    ∃ d : (External e → ZMod 2) →+ State e, ∀ p : Solution e 0, d p.val.2 = p.val := by
  let E := Equiv.ofBijective _ (projection_bijective e he i rank hdec 0)
  let f (x : External e → ZMod 2) := E.symm (fun u => x u.val)
  have hf (x : External e → ZMod 2) (u : incoming e i) : (f x).val.2 u.val = x u.val :=
    congrFun (E.apply_symm_apply _) u
  have ha (x y : External e → ZMod 2) : (f (x+y)).val = (f x).val + (f y).val := by
    let p : Solution e 0 := ⟨(f x).val + (f y).val, by rw [rhs_add, (f x).property, (f y).property, add_zero]⟩
    have h : E (f (x+y)) = E p := by
      funext u
      change (f (x+y)).val.2 u.val = (f x).val.2 u.val + (f y).val.2 u.val
      rw [hf, hf, hf, Pi.add_apply]
    exact congrArg Subtype.val (E.injective h)
  exact ⟨AddMonoidHom.mk' (fun x => (f x).val) ha,fun p => congrArg Subtype.val (E.symm_apply_apply p)⟩

theorem affine_correction (r : C → ZMod 2) (s : O × S → ZMod 2) :
    ∃ (p₀ : State e) (a : External e → ZMod 2) (b : ZMod 2), rhs e p₀ = r ∧
      ∀ p : Solution e 0, (∑ v, s v * (p.val + p₀).1 v.1) = b + ∑ u, a u * p.val.2 u := by
  obtain ⟨p₀,_⟩ := (projection_bijective e he i rank hdec r).2 0
  obtain ⟨d,hd⟩ := decoder e he i rank hdec
  let L : State e →+ ZMod 2 := AddMonoidHom.mk' (fun p => ∑ v, s v * p.1 v.1) (by
    intro x y
    simp only [Prod.fst_add, Pi.add_apply, mul_add, Finset.sum_add_distrib])
  obtain ⟨a,ha⟩ := coefficients (L.comp d)
  refine ⟨p₀.val,a,L p₀.val,p₀.property,fun p => ?_⟩
  change L (p.val + p₀.val) = _
  rw [map_add, ← ha, AddMonoidHom.comp_apply, hd, add_comm]

end
end ZilberPink.Spectrum.Parity

/-!
## Recovering the ideal code after arbitrary signs and check values

Summing over all input words reduces to summing over network
solutions. Translation and the induced external character undo
the changes without affecting the norm of any error.
-/

namespace ZilberPink.Spectrum.Parity
open private Raw.sum_image from ZilberPink.Spectrum.Restriction
noncomputable section
variable {C O S : Type} [Fintype C] [Fintype O] [Fintype S]
  [DecidableEq C] [DecidableEq O] [DecidableEq S] (e : S → O → C)
  (K : Type*) [Field K]

/-- Independent shared bits, one per origin. -/
def repeatPort (w : bits O) (v : O × S) := w v.1

def sharedInput : bits (O × S) → K := (Code.array K repeatPort).val

def checksOutput : bits (External e) → K := (Code.array K (fun p : Solution e 0 => p.val.2)).val

private theorem sum_solutions (r : bits C) (y : bits (External e)) (v : bits O → K) :
    (∑ x, if rhs e (x,y) = r then v x else 0) =
    ∑ p : Solution e r, if p.val.2 = y then v p.val.1 else 0 := by
  classical
  let h (p : State e) := if p.2 = y then v p.1 else 0
  change _ = ∑ p : Solution e r, h p.val
  rw [← Finset.sum_subtype (Finset.univ.filter fun p => rhs e p = r) (by simp) h,
    Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single y]
  · simp [h]
  · intro z _ hz
    simp [h,hz]
  simp

variable (L : bits (O × S) × bits (External e) → bits C)
    (hr : ∀ w y, L (repeatPort w, y) = rhs e (w,y))
include hr

private theorem response (s : bits (O × S)) (r : bits C) (y : bits (External e)) :
    G L (fun (_ : Unit) => sharedInput K) s r () y =
      ∑ p : Solution e r, if p.val.2 = y then paritySign K s (repeatPort p.val.1) else 0 := by
  classical
  letI := Classical.decEq (bits (O × S))
  let v x := if L (x,y) = r then paritySign K s x else 0
  have hv : G L (fun (_ : Unit) => sharedInput K) s r () y =
      ∑ x, v x * (∑ w, if repeatPort w = x then 1 else 0) := by
    simp only [G, sharedInput, Code.array, v, ite_mul, zero_mul]
  rw [hv, Raw.sum_image]
  simp only [mul_one, v, hr]
  exact sum_solutions e K r y _

theorem restore_response (he : ∀ j, Function.Injective (e j)) (i : S) (rank : C → ℕ)
    (hdec : ∀ o j, j ≠ i → rank (e j o) < rank (e i o))
    (s : bits (O × S)) (r : bits C) :
    ∃ (p a : bits (External e)) (b : K), b^2 = 1 ∧
      ∀ y, checksOutput e K y =
        b * paritySign K a y * G L (fun (_ : Unit) => sharedInput K) s r () (y+p) := by
  classical
  obtain ⟨p,a,b,hp,hab⟩ := affine_correction e he i rank hdec r s
  refine ⟨p.2,a,bitSign K b,bitSign_sq K b,fun y => ?_⟩
  rw [response e K L hr, ← (affineEquiv e p hp).sum_comp, Finset.mul_sum]
  unfold checksOutput Code.array
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : q.val.2 = y
  · have hw : (affineEquiv e p hp q).val.2 = y + p.2 := congrArg (· + p.2) h
    have hs : paritySign K s (repeatPort (affineEquiv e p hp q).val.1) =
        bitSign K b * paritySign K a y := h ▸ paritySign_affine K (hab q)
    rw [if_pos h, if_pos hw, hs, ← pow_two, mul_pow, bitSign_sq, paritySign_sq, mul_one]
  have hw : (affineEquiv e p hp q).val.2 ≠ y + p.2 := fun he => h (add_right_cancel he)
  rw [if_neg h, if_neg hw, mul_zero]

end
end ZilberPink.Spectrum.Parity
