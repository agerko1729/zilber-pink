import ZilberPink.PointBounds.TensorTests

/-!
# The infinitesimal action on tensor positions

## Infinitesimal actions at individual tensor positions

An ordered Plücker word has a row and a column at each position.
Only the row letters move. At the padding letter the derivative is zero.
-/

namespace ZilberPink.Coordinates.HodgeTensors
open Tensor EndHodge Matrix
noncomputable section

variable {r m k : ℕ}
local notation "W" => Word r m k
local notation "P" => Fin k × Fin m

def letter (i : W) (l : P) : Option (Fin r) := (i l.1).1 l.2

def entry (X : Mat r) : Matrix (Option (Fin r)) (Option (Fin r)) ℂ
  | .some a, .some b => X a b
  | _, _ => 0

/-- Apply `X` to the indicated row letter, with zero action on the padding
letter and the identity on every other tensor factor. -/
def slot (l : P) (X : Mat r) : Matrix W W ℂ := fun i j =>
  if (∀ a, (i a).2 = (j a).2) ∧ (∀ b, b ≠ l → letter i b = letter j b)
  then entry X (letter i l) (letter j l) else 0

def slotLinear (l : P) : Mat r →ₗ[ℂ] Matrix W W ℂ where
  toFun := slot l
  map_add' X Y := by
    ext i j
    simp only [Matrix.add_apply, slot]
    split
    · cases letter i l <;> cases letter j l <;> simp [entry]
    · rw [add_zero]
  map_smul' c X := by
    ext i j
    simp only [Matrix.smul_apply, slot]
    split
    · cases letter i l <;> cases letter j l <;> simp [entry]
    · rw [smul_zero]

local notation "E" => Matrix (Option (Fin r)) (Option (Fin r)) ℂ

/-! Allowing a different endomorphism at every row position makes the
intertwining identity a product of identities on individual letters. -/

private def productMatrix {I : Type} {n : ℕ} (A : Fin n → Matrix I I ℂ) :
    Matrix (Fin n → I) (Fin n → I) ℂ := fun i j => ∏ l, A l (i l) (j l)

private theorem productMatrix_mul {I : Type} [Fintype I] {n : ℕ} (A B : Fin n → Matrix I I ℂ) :
    productMatrix (fun l => A l * B l) = productMatrix A * productMatrix B := by
  ext i j
  simp only [productMatrix, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

private def onWords (A : P → E) : Matrix W W ℂ :=
  productMatrix (fun a => Stack.block (productMatrix (fun b => A (a, b))))

private theorem onWords_mul (A B : P → E) :
    onWords (fun l => A l * B l) = onWords A * onWords B := by
  simp only [onWords, productMatrix_mul, Stack.block_mul]

private theorem onWords_apply (A : P → E) (i j : W) :
    onWords A i j = if ∀ a, (i a).2 = (j a).2 then ∏ l, A l (letter i l) (letter j l) else 0 := by
  simp only [onWords, productMatrix, Stack.block]
  split
  · rename_i h
    simp only [h, ↓reduceIte, Fintype.prod_prod_type, letter]
  · rename_i h
    obtain ⟨a, ha⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ a) (if_neg ha)

private theorem rho_eq (T : Mat r) : rho m k T = onWords (fun _ => pad T) := rfl

private theorem slot_eq_prod (l : P) (X : Mat r) (i j : W) (h : ∀ a, (i a).2 = (j a).2) :
    slot l X i j = (∏ b ∈ Finset.univ.erase l, (1 : E) (letter i b) (letter j b))
      * entry X (letter i l) (letter j l) := by
  by_cases hg : ∀ b, b ≠ l → letter i b = letter j b
  · rw [slot, if_pos ⟨h, hg⟩, Finset.prod_eq_one, one_mul]
    intro b hb
    rw [hg b (Finset.ne_of_mem_erase hb), Matrix.one_apply_eq]
  · rw [slot, if_neg (fun hh => hg hh.2)]
    push Not at hg
    obtain ⟨b, hb, he⟩ := hg
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩), zero_mul]
    exact Matrix.one_apply_ne he

private theorem slot_eq (l : P) (X : Mat r) :
    slot l X = onWords (fun b => if b = l then entry X else 1) := by
  ext i j
  rw [onWords_apply]
  split
  · rename_i h
    rw [slot_eq_prod l X i j h, ← Finset.prod_erase_mul _ _ (Finset.mem_univ l), if_pos rfl]
    refine congrArg (· * entry X (letter i l) (letter j l)) (Finset.prod_congr rfl fun b hb => ?_)
    rw [if_neg (Finset.ne_of_mem_erase hb)]
  · rename_i h
    rw [slot, if_neg (fun hh => h hh.1)]

private theorem entry_intertwines {X Y T : Mat r} (h : Y * T = T * X) :
    entry Y * pad T = pad T * entry X := by
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_option]
  cases i <;> cases j <;> simp [entry, pad, ← Matrix.mul_apply, h]

/-- Intertwining holds at each position, even for a singular map. -/
theorem slot_intertwines (l : P) {X Y T : Mat r} (h : Y * T = T * X) :
    slot l Y * rho m k T = rho m k T * slot l X := by
  rw [slot_eq, slot_eq, rho_eq, ← onWords_mul, ← onWords_mul]
  refine congrArg onWords (funext fun b => ?_)
  split
  · exact entry_intertwines h
  · rw [one_mul, mul_one]

theorem slot_change (l : P) (X T : Mat r) (ht : IsUnit T.det) :
    slot l (T * X * T⁻¹) * rho m k T = rho m k T * slot l X :=
  slot_intertwines l (by rw [mul_assoc, nonsing_inv_mul _ ht, mul_one])

/-- Product rule for the ordered Plücker representation along any
real differentiable arc through the identity. -/
theorem slot_derivative (X : Mat r) {F : ℝ → Mat r} (h₀ : F 0 = 1)
    (hd : ∀ a b, HasDerivAt (fun t => F t a b) (X a b) 0) (i j : W) :
    HasDerivAt (fun t => rho m k (F t) i j) ((∑ l : P, slot l X) i j) 0 := by
  have h (a b : Option (Fin r)) : HasDerivAt (fun t => pad (F t) a b) (entry X a b) 0 := by
    cases a <;> cases b
    · exact hasDerivAt_const ..
    · exact hasDerivAt_const ..
    · exact hasDerivAt_const ..
    · exact hd _ _
  simp only [rho_eq, onWords_apply, Matrix.sum_apply]
  by_cases hc : ∀ a, (i a).2 = (j a).2
  · simp only [if_pos hc, slot_eq_prod _ X i j hc]
    have ht := HasDerivAt.fun_finsetProd (u := Finset.univ)
      (fun l _ => h (letter i l) (letter j l))
    rw [h₀, pad_one] at ht
    exact ht
  · simp only [slot, hc, false_and, ↓reduceIte, Finset.sum_const_zero]
    exact hasDerivAt_const ..

/-- The sum over positions recovers the complex infinitesimal action. -/
theorem sum_slot (X : Mat r) :
    ∑ l : P, slot l X = Intrinsic.infinitesimal m k (pack X) := by
  refine Matrix.ext_iff_mulVec.mpr fun v => funext fun i => ?_
  have h := Intrinsic.flow (pack X) v i
  rw [unpack_pack] at h
  refine HasDerivAt.unique ?_ h
  exact HasDerivAt.fun_sum fun j _ =>
    (slot_derivative X (expFlow_zero X) (expFlow_deriv X) i j).mul_const _

end
end ZilberPink.Coordinates.HodgeTensors

/-!
## Matrix units at a tensor position

A matrix unit permutes the word coordinates and sets some of them
to zero. Its action preserves integrality and does not increase the
Euclidean norm.
-/

namespace ZilberPink.Coordinates.HodgeTensors
open Tensor EndHodge Matrix Segre
noncomputable section

variable {r m k : ℕ}
local notation "W" => Word r m k
local notation "P" => Fin k × Fin m

/-- The columns give the actions of the matrix units on `u` at position `l`. -/
def column (l : P) (u : W → ℂ) : Matrix W (Fin (r * r)) ℂ :=
  fun i s => (slot l (unpack (Pi.single s 1))).mulVec u i

theorem column_apply (l : P) (u : W → ℂ) (x : Vec (r * r)) :
    (column l u).mulVec x = (slot l (unpack x)).mulVec u := by
  funext i
  simp only [column, mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : (∀ a, (i a).2 = (j a).2) ∧ (∀ b, b ≠ l → letter i b = letter j b)
  · simp only [slot, if_pos h]
    cases letter i l <;> cases letter j l <;> simp [entry, unpack, Pi.single_apply, mul_comm]
  simp only [slot, if_neg h, zero_mul, Finset.sum_const_zero]

theorem column_change (l : P) (u : W → ℂ) (T : Mat r) (ht : IsUnit T.det) :
    column l ((rho m k T).mulVec u) * action T = rho m k T * column l u := by
  refine Matrix.ext_iff_mulVec.mpr fun x => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, column_apply, column_apply, action, unpack_mulVec,
    mulVec_mulVec, mulVec_mulVec, slot_change _ _ _ ht]

private def exchange (l : P) (a b : Fin r) : Equiv.Perm W :=
  Equiv.piCongrRight fun j =>
    (Equiv.piCongrRight fun p =>
      if (j, p) = l then Equiv.swap (some a) (some b) else Equiv.refl _).prodCongr (.refl _)

private theorem unit_entry (a b : Fin r) (x y : Option (Fin r)) :
    entry (unpack (Pi.single (index a b) 1)) x y =
      if x = some a ∧ y = some b then 1 else 0 := by
  cases x <;> cases y <;> simp [entry, unpack, Pi.single_apply, index]

private theorem unit_slot (l : P) (a b : Fin r) (i j : W) :
    slot l (unpack (Pi.single (index a b) 1)) i j =
      if letter i l = some a ∧ j = exchange l a b i then 1 else 0 := by
  have he (q : P) : letter (exchange l a b i) q =
      (if q = l then Equiv.swap (some a) (some b) else Equiv.refl _) (letter i q) := rfl
  have hh :
      ((∀ p, (i p).2 = (j p).2) ∧ (∀ q, q ≠ l → letter i q = letter j q)) ∧
        (letter i l = some a ∧ letter j l = some b) ↔
      letter i l = some a ∧ j = exchange l a b i := by
    constructor
    · rintro ⟨⟨hc, hr⟩, ha, hb⟩
      refine ⟨ha, funext fun p => Prod.ext ?_ (hc p).symm⟩
      funext t
      change letter j (p, t) = letter (exchange l a b i) (p, t)
      rw [he]
      by_cases h : (p, t) = l
      · simp [h, ha, hb]
      simp [h, hr _ h]
    · rintro ⟨ha, rfl⟩
      refine ⟨⟨fun _ => rfl, fun q h => ?_⟩, ha, ?_⟩
      · simp [he, h]
      simp [he, ha]
  simp only [slot, unit_entry, ← ite_and, hh]

private theorem column_entry (l : P) (u : W → ℂ) (i : W) (a b : Fin r) :
    column l u i (index a b) = if letter i l = some a then u (exchange l a b i) else 0 := by
  simp only [column, mulVec, dotProduct, unit_slot]
  by_cases h : letter i l = some a <;> simp [h, ite_mul]

theorem column_integral (l : P) {u : W → ℂ} (hu : IntegralVec u) :
    FixedSpan.Integral (column l u) := by
  intro i s
  obtain ⟨a, b, rfl⟩ := exists_index s
  rw [column_entry]
  split
  · exact hu _
  exact ⟨0, Int.cast_zero⟩

theorem column_bound (l : P) (u : W → ℂ) (s : Fin (r * r)) :
    ∑ i, ‖column l u i s‖^2 ≤ ∑ i, ‖u i‖^2 := by
  obtain ⟨a, b, rfl⟩ := exists_index s
  calc
    _ ≤ ∑ i, ‖u (exchange l a b i)‖^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [column_entry]
      split
      · exact le_rfl
      simp
    _ = _ := Equiv.sum_comp (exchange l a b) (fun i => ‖u i‖^2)

end
end ZilberPink.Coordinates.HodgeTensors
