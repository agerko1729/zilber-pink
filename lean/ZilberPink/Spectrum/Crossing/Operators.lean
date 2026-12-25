import ZilberPink.Spectrum.Crossing.States
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Abel
import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Integral operators on finite fermion states

A basis vector is a subset of the modes below the cutoff. Inserting
a mode contributes one minus sign for each occupied earlier mode.
Erasure is the transpose in this basis.
-/

namespace ZilberPink.Spectrum.Fermion

abbrev Cut (M : ℕ) := ↥(Finset.range M).powerset
abbrev Mat (M : ℕ) := Matrix (Cut M) (Cut M) ℤ

private def sign (r : ℕ) (I : Finset ℕ) : ℤ := ∏ i ∈ I, if i < r then -1 else 1

def create (M r : ℕ) : Mat M :=
  fun α β => if r ∉ β.val ∧ insert r β.val = α.val then sign r β.val else 0

def erase (M r : ℕ) : Mat M := (create M r).transpose

theorem create_weight (M r : ℕ) (α β : Cut M) (h : create M r α β ≠ 0) :
    (energy α.val : ℤ) - energy β.val = 2 * (r : ℤ) + 1 := by
  unfold create at h
  split at h
  · rename_i hi
    rw [← hi.2, energy, Finset.sum_insert hi.1]
    simp [energy]
  exact (h rfl).elim

theorem erase_weight (M r : ℕ) (α β : Cut M) (h : erase M r α β ≠ 0) :
    (energy α.val : ℤ) - energy β.val = -(2 * (r : ℤ) + 1) := by
  rw [← create_weight M r β α h, neg_sub]

end ZilberPink.Spectrum.Fermion

/-!
## Integral canonical anticommutation relations

Each row or column of an operator has at most one nonzero
entry. Composing two operators therefore compares two orders
of insertion or deletion in the subset basis.
-/

namespace ZilberPink.Spectrum.Fermion
variable {M : ℕ}

private theorem sign_square (i : ℕ) (a : Finset ℕ) : sign i a * sign i a = 1 := by
  unfold sign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ => ?_
  split <;> simp

private theorem sign_erase (j : ℕ) {a : Finset ℕ} {i : ℕ} (h : i ∈ a) :
    sign j a = (if i < j then -1 else 1) * sign j (a.erase i) :=
  (Finset.mul_prod_erase _ _ h).symm

private theorem create_row (i : ℕ) (a b : Cut M) :
    create M i a b = if i ∈ a.val ∧ a.val.erase i = b.val then sign i a.val else 0 := by
  have he : (i ∉ b.val ∧ insert i b.val = a.val) ↔ (i ∈ a.val ∧ a.val.erase i = b.val) := by
    simp only [Finset.ext_iff, Finset.mem_insert, Finset.mem_erase]
    grind
  simp only [create, he]
  split
  · rename_i h
    simp [sign_erase i h.1, h.2]
  rfl

private theorem erase_mem (i : ℕ) (a : Cut M) : a.val.erase i ∈ (Finset.range M).powerset :=
  Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans (Finset.mem_powerset.mp a.property))

private theorem overlap (A B : Prop) [Decidable A] [Decidable B]
    (u v : Finset ℕ) (a b : ℤ) (hu : u ∈ (Finset.range M).powerset) :
    ∑ t : Cut M, (if A ∧ u = t.val then a else 0) * (if B ∧ v = t.val then b else 0) =
      if A ∧ B ∧ u = v then a * b else 0 := by
  rw [Fintype.sum_eq_single (⟨u, hu⟩ : Cut M)]
  · by_cases h : A <;> simp [h, eq_comm]
  intro y hy
  have he : u ≠ y.val := fun hh => hy (Subtype.ext hh.symm)
  simp [he]

private theorem create_twice (i j : ℕ) (a b : Cut M) :
    (create M i * create M j) a b =
      if i ∈ a.val ∧ j ∉ b.val ∧ a.val.erase i = insert j b.val then sign i a.val * sign j b.val
      else 0 := by
  rw [Matrix.mul_apply]
  simp_rw [create_row i a]
  exact overlap _ _ _ _ _ _ (erase_mem i a)

theorem create_add (M i j : ℕ) : create M i * create M j + create M j * create M i = 0 := by
  ext a b
  rw [Matrix.add_apply, Matrix.zero_apply, create_twice, create_twice]
  have he : (i ∈ a.val ∧ j ∉ b.val ∧ a.val.erase i = insert j b.val) ↔
      (j ∈ a.val ∧ i ∉ b.val ∧ a.val.erase j = insert i b.val) := by
    simp only [Finset.ext_iff, Finset.mem_erase, Finset.mem_insert]
    grind
  by_cases h : i ∈ a.val ∧ j ∉ b.val ∧ a.val.erase i = insert j b.val
  · have h' := he.mp h
    have hne : i ≠ j := by
      intro e
      subst j
      have := Finset.mem_insert_self i b.val
      rw [← h.2.2] at this
      simp at this
    rw [if_pos h, if_pos h', sign_erase i h.1, sign_erase j h'.1, h.2.2, h'.2.2]
    rcases lt_or_gt_of_ne hne with hl | hl <;>
      simp [sign, Finset.prod_insert, h.2.1, h'.2.1, hl, hl.not_gt, mul_comm]
  rw [if_neg h, if_neg (mt he.mpr h), add_zero]

theorem erase_add (M i j : ℕ) : erase M i * erase M j + erase M j * erase M i = 0 := by
  simpa [erase, Matrix.transpose_add, Matrix.transpose_mul] using
    congrArg Matrix.transpose (create_add M j i)

private theorem erase_create (i j : ℕ) (hi : i < M) (a b : Cut M) :
    (erase M i * create M j) a b =
      if i ∉ a.val ∧ j ∉ b.val ∧ insert i a.val = insert j b.val then sign i a.val * sign j b.val
      else 0 := by
  have h : insert i a.val ∈ (Finset.range M).powerset :=
    Finset.mem_powerset.mpr (Finset.insert_subset (Finset.mem_range.mpr hi) (Finset.mem_powerset.mp a.2))
  exact overlap _ _ _ _ _ _ h

private theorem create_erase (i j : ℕ) (a b : Cut M) :
    (create M j * erase M i) a b =
      if j ∈ a.val ∧ i ∈ b.val ∧ a.val.erase j = b.val.erase i then sign j a.val * sign i b.val
      else 0 := by
  simp only [Matrix.mul_apply, erase, Matrix.transpose_apply, create_row]
  exact overlap _ _ _ _ _ _ (erase_mem j a)

theorem mixed (M i j : ℕ) (hi : i < M) (hj : j < M) :
    erase M i * create M j + create M j * erase M i = if i = j then 1 else 0 := by
  by_cases he : i = j
  · subst i
    rw [if_pos rfl]
    ext a b
    rw [Matrix.add_apply, erase_create _ _ hj, create_erase, Matrix.one_apply]
    by_cases hab : a = b
    · subst b
      by_cases hx : j ∈ a.val <;> simp [hx, sign_square]
    have hi' : ¬ (j ∉ a.val ∧ j ∉ b.val ∧ insert j a.val = insert j b.val) := by
      rintro ⟨h₁, h₂, h₃⟩
      apply hab
      apply Subtype.ext
      rw [← Finset.erase_insert h₁, ← Finset.erase_insert h₂, h₃]
    have hd' : ¬ (j ∈ a.val ∧ j ∈ b.val ∧ a.val.erase j = b.val.erase j) := by
      rintro ⟨h₁, h₂, h₃⟩
      apply hab
      apply Subtype.ext
      rw [← Finset.insert_erase h₁, ← Finset.insert_erase h₂, h₃]
    rw [if_neg hi', if_neg hd', if_neg hab, add_zero]
  rw [if_neg he]
  ext a b
  rw [Matrix.add_apply, erase_create _ _ hi, create_erase, Matrix.zero_apply]
  have huv : (i ∉ a.val ∧ j ∉ b.val ∧ insert i a.val = insert j b.val) ↔
      (j ∈ a.val ∧ i ∈ b.val ∧ a.val.erase j = b.val.erase i) := by
    simp only [Finset.ext_iff, Finset.mem_insert, Finset.mem_erase]
    grind
  by_cases h : j ∈ a.val ∧ i ∈ b.val ∧ a.val.erase j = b.val.erase i
  · rw [if_pos (huv.mpr h), if_pos h, sign_erase i h.1, sign_erase j h.2.1, sign_erase j h.1,
      sign_erase i h.2.1, h.2.2]
    rcases lt_or_gt_of_ne he with hl | hl <;> simp [hl, hl.not_gt, mul_comm]
  rw [if_neg (mt huv.mp h), if_neg h, add_zero]

end ZilberPink.Spectrum.Fermion

/-! ## Integral, normally ordered vertex operators at a finite cutoff -/

namespace ZilberPink.Spectrum.Fermion

def sgn (n : ℕ) : ℤ := (-1)^n

@[simp] theorem sgn_zero : sgn 0 = 1 := rfl

@[simp] theorem sgn_succ (n : ℕ) : sgn (n+1) = -sgn n := by simp [sgn, pow_succ]

@[simp] theorem sgn_sq (n : ℕ) : sgn n * sgn n = 1 := by simp [sgn, ←mul_pow]

def C (M i : ℕ) : Mat M := ∑ r ∈ Finset.range M, (r.choose i : ℤ) • create M r

def D (M i : ℕ) : Mat M :=
  ∑ r ∈ Finset.range M, (sgn i * ((r+i).choose i : ℤ)) • erase M r

def V (M : ℕ) : List ℕ → Mat M
  | [] => 1
  | i :: I => C M i * V M I + sgn I.length • (V M I * D M i)

end ZilberPink.Spectrum.Fermion

/-! ## Graded commutators of finite vertex operators -/

namespace ZilberPink.Spectrum.Fermion
variable (M : ℕ)

private def bracket (a : Mat M) (J : List ℕ) :=
  a * V M J - sgn J.length • (V M J * a)

private theorem bracket_cons (a : Mat M) (i : ℕ) (J : List ℕ) :
    bracket M a (i :: J) =
      (a * C M i + C M i * a) * V M J + V M J * (a * D M i + D M i * a) +
        (sgn J.length • (bracket M a J * D M i) - C M i * bracket M a J) := by
  simp only [bracket, V, List.length_cons, sgn_succ, neg_smul, neg_mul, mul_add, add_mul, mul_sub, sub_mul,
    mul_smul_comm, smul_mul_assoc, smul_add, smul_sub, smul_smul, sgn_sq, one_smul, mul_assoc]
  abel

private theorem bracket_V (a : Mat M) (c : ℕ → ℤ)
    (h : ∀ i x, (a * C M i + C M i * a) * x + x * (a * D M i + D M i * a) = c i • x)
    (J : List ℕ) :
    bracket M a J = ∑ j : Fin J.length, (sgn j.val * c J[j]) • V M (J.eraseIdx j.val) := by
  induction J with
  | nil => simp [bracket, V]
  | cons i J ih =>
    rw [bracket_cons, h, ih, Finset.sum_mul, Finset.smul_sum, Finset.mul_sum, ←Finset.sum_sub_distrib]
    simp only [List.length_cons, Fin.sum_univ_succ]
    change _ = (sgn 0 * c i) • V M J +
      ∑ j : Fin J.length, (sgn (j.val+1) * c J[j]) • V M (i :: J.eraseIdx j.val)
    rw [sgn_zero, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hs : sgn J.length = - sgn (J.eraseIdx j.val).length := by
      exact (congrArg sgn (List.length_eraseIdx_add_one j.isLt).symm).trans (sgn_succ _)
    rw [hs, sgn_succ, V, neg_mul, neg_smul, smul_mul_assoc, mul_smul_comm, smul_add]
    rw [smul_comm (sgn (J.eraseIdx j.val).length)]
    simp only [neg_smul]
    abel

private theorem anti_sum (a : Mat M) (f : ℕ → ℤ) (b : ℕ → Mat M) :
    a * (∑ r ∈ Finset.range M, f r • b r) + (∑ r ∈ Finset.range M, f r • b r) * a =
      ∑ r ∈ Finset.range M, f r • (a * b r + b r * a) := by
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, smul_add, Finset.sum_add_distrib]

private theorem anti_one (a : Mat M) (f : ℕ → ℤ) (b : ℕ → Mat M) (r : ℕ) (hr : r < M)
    (h : ∀ j, j < M → a * b j + b j * a = if j = r then 1 else 0) :
    a * (∑ j ∈ Finset.range M, f j • b j) + (∑ j ∈ Finset.range M, f j • b j) * a = f r • 1 := by
  rw [anti_sum, Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr hr), h r hr, if_pos rfl]
  intro j hj hne
  rw [h j (Finset.mem_range.mp hj), if_neg hne, smul_zero]

theorem erase_V (r : ℕ) (hr : r < M) (J : List ℕ) :
    erase M r * V M J - sgn J.length • (V M J * erase M r) =
      ∑ j : Fin J.length, (sgn j.val * (r.choose J[j] : ℤ)) • V M (J.eraseIdx j.val) := by
  apply bracket_V M _ (fun i => (r.choose i : ℤ))
  intro i x
  have hm (j : ℕ) (hj : j < M) :
      erase M r * create M j + create M j * erase M r = if j = r then 1 else 0 := by
    simpa only [eq_comm (a := r)] using mixed M r j hr hj
  rw [C, anti_one M _ _ _ r hr hm, D, anti_sum]
  simp only [erase_add, smul_zero, Finset.sum_const_zero, mul_zero, add_zero, smul_mul_assoc, one_mul]

theorem create_V (r : ℕ) (hr : r < M) (J : List ℕ) :
    create M r * V M J - sgn J.length • (V M J * create M r) =
      ∑ j : Fin J.length, (sgn j.val * (sgn J[j] * ((r+J[j]).choose J[j] : ℤ))) • V M (J.eraseIdx j.val) := by
  apply bracket_V M _ (fun i => sgn i * ((r+i).choose i : ℤ))
  intro i x
  have hm (j : ℕ) (hj : j < M) :
      create M r * erase M j + erase M j * create M r = if j = r then 1 else 0 := by
    rw [add_comm, mixed M j r hj hr]
  rw [D, anti_one M _ _ _ r hr hm, C, anti_sum]
  simp only [create_add, smul_zero, Finset.sum_const_zero, zero_mul, zero_add, mul_smul_comm, mul_one]

end ZilberPink.Spectrum.Fermion

/-!
## Energy degrees of truncated fields

Extract the coefficient at each integer power by retaining just
the matrix entries of that energy difference.
-/

namespace ZilberPink.Spectrum.Fermion

def wt (J : List ℕ) := 2 * J.sum + J.length

theorem wt_erase (J : List ℕ) (j : Fin J.length) :
    wt J = wt (J.eraseIdx j.val) + (2*J[j]+1) := by
  have h := List.getElem_cons_eraseIdx_perm j.isLt
  have hl := h.length_eq
  have hs := h.sum_eq
  simp only [List.length_cons, List.sum_cons] at hl hs
  unfold wt
  change _ = _ + (2*J[j.val]+1)
  omega

variable {M : ℕ}

def mask (d : ℤ) : Mat M →ₗ[ℤ] Mat M where
  toFun A α β := if (energy α.val : ℤ) - energy β.val = d then A α β else 0
  map_add' A B := by ext α β; simp [Matrix.add_apply]; split <;> simp_all
  map_smul' c A := by ext α β; simp [Matrix.smul_apply, mul_ite]

@[simp] theorem mask_apply (d : ℤ) (A : Mat M) (α β) :
    mask d A α β = if (energy α.val : ℤ) - energy β.val = d then A α β else 0 := rfl

def Y (M : ℕ) (J : List ℕ) (s : ℤ) := mask (2*s+wt J) (V M J)

def shifts (A : Mat M) (d : ℤ) : Prop :=
  ∀ α β, A α β ≠ 0 → (energy α.val:ℤ) - energy β.val = d

theorem mask_left {A : Mat M} {d : ℤ} (h : shifts A d) (B : Mat M) (c : ℤ) :
    mask (d+c) (A * B) = A * mask c B := by
  ext α β
  simp only [mask_apply, Matrix.mul_apply]
  have he (γ : Cut M) (hh : A α γ ≠ 0) :
      (energy α.val:ℤ) - energy β.val = d+c ↔ (energy γ.val:ℤ) - energy β.val = c := by
    have := h _ _ hh
    omega
  split
  · rename_i ht
    refine Finset.sum_congr rfl fun γ _ => ?_
    by_cases hy : A α γ = 0
    · simp [hy]
    rw [if_pos ((he _ hy).mp ht)]
  rename_i ht
  symm
  refine Finset.sum_eq_zero fun γ _ => ?_
  by_cases hy : A α γ = 0
  · simp [hy]
  rw [if_neg (mt (he _ hy).mpr ht), mul_zero]


theorem mask_right {A : Mat M} {d : ℤ} (h : shifts A d) (B : Mat M) (c : ℤ) :
    mask (d+c) (B * A) = mask c B * A := by
  ext α β
  simp only [mask_apply, Matrix.mul_apply]
  have he (γ : Cut M) (hh : A γ β ≠ 0) :
      (energy α.val:ℤ) - energy β.val = d+c ↔ (energy α.val:ℤ) - energy γ.val = c := by
    have := h _ _ hh
    omega
  split
  · rename_i ht
    refine Finset.sum_congr rfl fun γ _ => ?_
    by_cases hy : A γ β = 0
    · simp [hy]
    rw [if_pos ((he _ hy).mp ht)]
  rename_i ht
  symm
  refine Finset.sum_eq_zero fun γ _ => ?_
  by_cases hy : A γ β = 0
  · simp [hy]
  rw [if_neg (mt (he _ hy).mpr ht), zero_mul]

end ZilberPink.Spectrum.Fermion

/-! ## Commutators of a mode and a field coefficient -/

namespace ZilberPink.Spectrum.Fermion

variable {M : ℕ}

private theorem mask_comm {A : Mat M} {d : ℤ} (h : shifts A d) (J : List ℕ) (s : ℤ)
    (q : Fin J.length → ℤ) (v : ℕ → ℤ)
    (hv : ∀ j : ℕ, d + (2*(j:ℤ)+1) = 2*v j)
    (hV : A * V M J - sgn J.length • (V M J * A) =
      ∑ j : Fin J.length, q j • V M (J.eraseIdx j.val)) :
    A * Y M J s - sgn J.length • (Y M J s * A) =
      ∑ j : Fin J.length, q j • Y M (J.eraseIdx j.val) (s + v J[j]) := by
  have he := congrArg (mask (d + (2*s + wt J))) hV
  rw [map_sub, map_smul, mask_left h, mask_right h, map_sum] at he
  refine he.trans (Finset.sum_congr rfl fun j _ => ?_)
  have ht := hv J[j]
  have hu := wt_erase J j
  have hh : d + (2*s + (wt J : ℤ)) = 2*(s+v J[j]) + wt (J.eraseIdx j.val) := by omega
  rw [map_smul, hh]
  rfl

theorem erase_Y (r : ℕ) (hr : r < M) (J : List ℕ) (s : ℤ) :
    erase M r * Y M J s - sgn J.length • (Y M J s * erase M r) =
      ∑ j : Fin J.length, (sgn j.val * (r.choose J[j] : ℤ)) •
        Y M (J.eraseIdx j.val) (s + ((J[j]:ℤ)-r)) := by
  exact mask_comm (erase_weight M r) J s _ (fun a => (a:ℤ)-r)
    (by intro; dsimp only; omega) (erase_V M r hr J)

theorem create_Y (r : ℕ) (hr : r < M) (J : List ℕ) (s : ℤ) :
    create M r * Y M J s - sgn J.length • (Y M J s * create M r) =
      ∑ j : Fin J.length, (sgn j.val * (sgn J[j] * ((r+J[j]).choose J[j] : ℤ))) •
        Y M (J.eraseIdx j.val) (s + ((r:ℤ)+J[j]+1)) := by
  exact mask_comm (create_weight M r) J s _ (fun a => (r:ℤ)+a+1)
    (by intro; dsimp only; omega) (create_V M r hr J)

end ZilberPink.Spectrum.Fermion
