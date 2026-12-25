import ZilberPink.Spectrum.Transport

/-! # An independent label on each edge of a star -/

namespace ZilberPink.Spectrum.Raw
noncomputable section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {K : Type*} [Field K]
  (D : κ → Type) [∀ i, Fintype (D i)]

open Classical in
def star : Raw (Option κ) K where
  site := Option.rec (motive := fun _ => Type) (∀ i, D i) D
  finite := Option.rec (inferInstance : Fintype (∀ i, D i)) (fun i => inferInstanceAs (Fintype (D i)))
  val x := if ∀ i, x none i = x (some i) then 1 else 0

end
end ZilberPink.Spectrum.Raw

/-!
## The spectral value of a star

Impose the individual edge constraints one at a time.
Each contributes a shared label of the corresponding size.
-/

namespace ZilberPink.Spectrum.Raw
open private diagonal_entry from ZilberPink.Spectrum.Semiring
noncomputable section
open Classical
variable {κ : Type} [Fintype κ] [DecidableEq κ] {K : Type*} [Field K]
  (D : κ → Type) [∀ i, Fintype (D i)]

private def part (s : Finset κ) : Raw (Option κ) K where
  site := (star (K := K) D).site
  finite := (star (K := K) D).finite
  val x := ∏ i ∈ s, if x none i = x (some i) then 1 else 0

private theorem part_full : (part D Finset.univ : Raw _ K).Same (star D) := by
  refine same_of_val (fun _ => Equiv.refl _) fun x => ?_
  change (∏ i, if x none i = x (some i) then (1 : K) else 0) =
    if ∀ i, x none i = x (some i) then 1 else 0
  rw [Fintype.prod_ite_zero, Finset.prod_const_one]

private theorem part_insert {p : κ} {s : Finset κ} (hp : p ∉ s) :
    (part D (insert p s) : Raw _ K).Same ((part D {p}).times (part D s)) := by
  constructor
  · refine restr_of_val (fun _ x => (x, x)) fun x => ?_
    change (part D (insert p s)).val x = (part D {p}).val x * (part D s).val x
    simp only [part, Finset.prod_insert hp, Finset.prod_singleton]
  let m : ∀ j, ((part D {p}).times (part D s) : Raw _ K).site j → (part D (insert p s) : Raw _ K).site j :=
    Option.rec (fun x i => if i = p then x.1 i else x.2 i) (fun i x => if i = p then x.1 else x.2)
  refine restr_of_val m fun x => ?_
  change (part D {p}).val (fun i => (x i).1) * (part D s).val (fun i => (x i).2) = _
  simp only [part, Finset.prod_singleton, Finset.prod_insert hp, m, ↓reduceIte]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  simp only [if_neg (show i ≠ p from fun he => hp (he ▸ hi))]

variable [∀ i, Nonempty (D i)]

private theorem part_ne (s : Finset κ) : Tensor.ofRaw (part D s : Raw _ K) ≠ 0 := by
  let d (i : κ) := Classical.arbitrary (D i)
  exact (Tensor.nonzero_iff _).mpr ⟨Option.rec d d, by simp [part]⟩

theorem star_ne : Tensor.ofRaw (star D : Raw _ K) ≠ 0 := by
  rw [← Tensor.eq_iff.mpr (part_full D)]
  exact part_ne D _

private theorem part_empty : (part D ∅ : Raw _ K).Same one :=
  ⟨restr_of_val (fun _ _ => ()) (fun _ => rfl), Tensor.bounded.one (part_ne D ∅)⟩

private def spoke (p : κ) (n : ℕ) : Raw (Option κ) K :=
  merge (fun i : Bool => if i then some p else none) (diagonal n)

omit [Fintype κ] in
private theorem spoke_entry (p : κ) (n : ℕ) (x : (spoke p n : Raw _ K).Index) :
    (spoke p n).val x = if x none ⟨false, rfl⟩ = x (some p) ⟨true, rfl⟩ then (1:K) else 0 := by
  let z (i : Bool) : Fin n := x (if i then some p else none) ⟨i, rfl⟩
  change (diagonal n : Raw Bool K).val z = _
  have h : z = (fun i => if i = false then z false else z true) := funext fun i => by cases i <;> rfl
  rw [h]
  exact (diagonal_entry (K := K) false (z false) (z true)).trans (if_congr Iff.rfl rfl rfl)

private theorem edge_restr (p : κ) {A B : Raw (Option κ) K} (w : B.Index)
    (u : A.site none → B.site none) (v : A.site (some p) → B.site (some p))
    (h : ∀ x y, u (x none) = y none → v (x (some p)) = y (some p) → A.val x = B.val y) : A.Restr B := by
  let g : ∀ j, A.site j → B.site j := fun j _ => w j
  refine restr_of_val (Function.update (Function.update g none u) (some p) v) (fun x => h x _ ?_ ?_)
  · simp
  · simp

private theorem part_single (p : κ) :
    (part D {p} : Raw _ K).Same (spoke p (Fintype.card (D p))) := by
  let e := Fintype.equivFin (D p)
  let d (i : κ) := Classical.arbitrary (D i)
  constructor
  · refine edge_restr p (fun _ _ => e (d p)) (fun x _ => e (x p)) (fun x _ => e x) ?_
    intro x y hu hv
    rw [spoke_entry, ←hu, ←hv]
    simp only [part, Finset.prod_singleton]
    exact if_congr e.apply_eq_iff_eq.symm rfl rfl
  refine edge_restr p (Option.rec d d) (fun x => Function.update d p (e.symm (x ⟨false, rfl⟩)))
    (fun x => e.symm (x ⟨true, rfl⟩)) ?_
  intro x y hu hv
  rw [spoke_entry]
  simp only [part, Finset.prod_singleton, ←hu, ←hv, Function.update_self, Equiv.apply_eq_iff_eq]
  exact if_congr Iff.rfl rfl rfl

theorem star_value (f : Tensor (Option κ) K →+* ℝ) (hf : MonotoneMap (· ≤ ·) f) :
    Real.log (f (Tensor.ofRaw (star D))) =
      ∑ i, Tensor.wireDist f none (some i) * Real.log (Fintype.card (D i)) := by
  have hp (s : Finset κ) : f (Tensor.ofRaw (part D s)) ≠ 0 := by
    have h := hf _ _ (Tensor.bounded.one (part_ne D s))
    rw [map_one] at h
    exact (zero_lt_one.trans_le h).ne'
  have h (s : Finset κ) : Real.log (f (Tensor.ofRaw (part D s))) =
      ∑ i ∈ s, Tensor.wireDist f none (some i) * Real.log (Fintype.card (D i)) := by
    induction s using Finset.induction_on with
    | empty => rw [Tensor.eq_iff.mpr (part_empty D), Tensor.one, map_one, Real.log_one, Finset.sum_empty]
    | insert p s hs ih =>
      rw [Tensor.eq_iff.mpr (part_insert D hs), Tensor.times, map_mul, Real.log_mul (hp _) (hp _),
        ih, Finset.sum_insert hs, Tensor.eq_iff.mpr (part_single D p)]
      exact congrArg (· + _) (Tensor.log_wire_label f hf none (some p) (Fintype.card (D p)))
  rw [←Tensor.eq_iff.mpr (part_full D)]
  exact h Finset.univ

end
end ZilberPink.Spectrum.Raw
