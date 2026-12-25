import Mathlib.Logic.Equiv.Basic
import ZilberPink.Spectrum.Semiring

/-!
# Contraction on an additional leg

A covector at the new leg gives an array on the original legs.
Restriction transports that covector by the local matrix transpose.
-/

namespace ZilberPink.Spectrum.Raw
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

def contract (A : Raw (Option ι) K) (w : A.site none → K) : Raw ι K :=
  ⟨fun i => A.site (some i), fun x => ∑ a, w a * A.val (Option.rec a x)⟩

theorem eval_split (A : Raw (Option ι) K) (l : ∀ i, A.site i → K) :
    A.eval l = (A.contract (l none)).eval (fun i => l (some i)) := by
  let e := (Equiv.piOptionEquivProd (β := A.site)).symm
  unfold eval
  rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  change _ = (∏ i, l (some i) (x i)) * ∑ a, l none a * A.val (Option.rec a x)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.prod_option, mul_comm (l none _), mul_assoc]
  rfl

theorem eval_contract (A : Raw (Option ι) K) (w : A.site none → K)
    (l : ∀ i, (A.contract w).site i → K) :
    (A.contract w).eval l = A.eval (Option.rec w l) :=
  (A.eval_split (Option.rec w l)).symm

theorem Restr.contract {A B : Raw (Option ι) K} (h : A.Restr B) (w : A.site none → K) :
    ∃ u : B.site none → K, (A.contract w).Restr (B.contract u) := by
  classical
  obtain ⟨m, hm⟩ := h
  let u := fun b => ∑ a, w a * m none a b
  refine ⟨u, fun i => m (some i), fun x => ?_⟩
  change (A.contract w).val x = (B.contract u).eval (fun i => m (some i) (x i))
  rw [← eval_delta _ x, eval_contract, eval_map m hm, eval_split]
  change (B.contract u).eval (fun i b => ∑ a, (if a = x i then 1 else 0) * m (some i) a b) = _
  simp

theorem contract_plus (A B : Raw (Option ι) K) (w : (A.plus B).site none → K) :
    ((A.plus B).contract w).Same
      ((A.contract (fun a => w (.inl a))).plus (B.contract (fun b => w (.inr b)))) := by
  refine same_of_eval (fun _ => Equiv.refl _) fun l => ?_
  rw [eval_contract, eval_plus, eval_plus, A.eval_split, B.eval_split]
  rfl

end
end ZilberPink.Spectrum.Raw

/-! ## Tensoring with an array trivial on the additional leg -/

namespace ZilberPink.Spectrum.Raw
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

def pad (X : Raw ι K) : Raw (Option ι) K where
  site := Option.rec Unit X.site
  finite := Option.rec (inferInstance : Fintype Unit) X.finite
  val x := X.val (fun i => x (some i))

theorem contract_pad_times (X : Raw ι K) (Y : Raw (Option ι) K) (w : (X.pad.times Y).site none → K) :
    ((X.pad.times Y).contract w).Same (X.times (Y.contract (fun b => w ((), b)))) := by
  refine same_of_val (fun _ => Equiv.refl _) fun x => ?_
  change ∑ u : Unit × Y.site none, w u * (X.pad.times Y).val (Option.rec u x) =
    X.val (fun i => (x i).1) * ∑ b, w ((), b) * Y.val (Option.rec b (fun i => (x i).2))
  rw [Fintype.sum_prod_type, Fintype.sum_unique, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  let t : (X.pad.times Y).Index := Option.rec ((), b) x
  have he : (fun i => (t i).2) = Option.rec b (fun i => (x i).2) :=
    funext fun i => by cases i <;> rfl
  change w ((), b) * (X.val (fun i => (x i).1) * Y.val (fun i => (t i).2)) = _
  rw [he, mul_left_comm]

theorem exists_contract_pad_times (X : Raw ι K) (Y : Raw (Option ι) K) (u : Y.site none → K) :
    ∃ w, ((X.pad.times Y).contract w).Same (X.times (Y.contract u)) :=
  ⟨fun b => u b.2, contract_pad_times X Y (fun b => u b.2)⟩

theorem Restr.pad {X Y : Raw ι K} (h : X.Restr Y) : X.pad.Restr Y.pad := by
  obtain ⟨m, hm⟩ := h
  let l : ∀ i, X.pad.site i → Y.pad.site i → K := Option.rec (fun _ _ => 1) m
  refine ⟨l, fun x => ?_⟩
  change X.val (fun i => x (some i)) = Y.pad.eval (fun i => l i (x i))
  rw [eval_split, hm]
  refine Finset.sum_congr rfl fun y _ => ?_
  change _ = (∏ i, m i (x (some i)) (y i)) * ∑ _ : Unit, 1 * Y.val y
  simp

end
end ZilberPink.Spectrum.Raw

/-! ## Padding descends to tensor classes -/

namespace ZilberPink.Spectrum.Tensor
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
local notation "T" => Tensor ι K
local notation "U" => Tensor (Option ι) K

def pad : T → U :=
  Quotient.map Raw.pad fun _ _ h => ⟨h.1.pad, h.2.pad⟩

theorem pad_raw (X : Raw ι K) : pad (ofRaw X) = ofRaw X.pad := rfl

theorem pad_mono : Monotone (pad : T → U) :=
  fun x y => Quotient.inductionOn₂ x y fun _ _ => Raw.Restr.pad

end
end ZilberPink.Spectrum.Tensor

/-! ## Padding preserves zero, one and products -/

namespace ZilberPink.Spectrum.Tensor
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
local notation "T" => Tensor ι K
local notation "R" => Raw (Option ι) K

theorem pad_zero : pad (0 : T) = 0 :=
  eq_iff.mpr ((Raw.zero.pad : R).zero_iff.mpr (fun _ => rfl))

theorem pad_one : pad (1 : T) = 1 := by
  apply eq_iff.mpr
  exact Raw.same_of_val (Option.rec (Equiv.refl Unit) (fun _ => Equiv.refl Unit)) (fun _ => rfl)

theorem pad_mul (x y : T) : pad (x * y) = pad x * pad y := by
  refine Quotient.inductionOn₂ x y fun X Y => eq_iff.mpr (Raw.same_of_val ?_ ?_)
  · exact Option.rec (Equiv.prodUnique Unit Unit).symm (fun _ => Equiv.refl _)
  intro t
  rfl

end
end ZilberPink.Spectrum.Tensor
