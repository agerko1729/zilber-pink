import ZilberPink.ArithmeticJets.Programs
import ZilberPink.YYMarkedGate
import ZilberPink.YYSwap
import ZilberPink.YABasis
import ZilberPink.YAAction
import ZilberPink.GateUniformShear
import ZilberPink.YALevel
import ZilberPink.LevelReturnMatrices
import ZilberPink.ArithmeticJets.Traces
import ZilberPink.AAHDyadic
import ZilberPink.AACAlphabet

/-!
# Reading the pointed trace by a shear

Loop instructions act on the main labels by inverse transpose.
Conjugating fixed additions implements the shear at all admissible
readings of the marked arithmetic line.
-/

namespace ZilberPink.CauchyGate.WireProgram

open Matrix Trace
noncomputable section
variable {D R : Type} [Fintype D] [DecidableEq D] [CommRing R]

/-- The external labels precede the main labels. Each register has
two real copies, including two scalar coordinates. -/
abbrev Reg (D R : Type) := Wire D → R
abbrev Pair (D R : Type) := Reg D R × Reg D R

def vec (p : Reg D R) (b : Bool) : D → R := fun j => p (b,some j)

/-- Right action of the block diagonal primal matrix on row vectors. -/
def pull (A : Matrix D D R) (c : R) (p : Reg D R) : Reg D R :=
  fun i => i.2.elim (p (i.1,none)*c) (vec p i.1 ᵥ* A)

omit [DecidableEq D] in
@[simp] theorem vec_pull (A : Matrix D D R) (c : R) (p : Reg D R) (b : Bool) :
    vec (pull A c p) b = vec p b ᵥ* A := rfl

omit [DecidableEq D] in
theorem pull_mul (A B : Matrix D D R) (c d : R) (p : Reg D R) :
    pull B d (pull A c p) = pull (A*B) (c*d) p := by
  funext ⟨b,j⟩
  cases j with
  | none => exact mul_assoc _ _ _
  | some j => exact congrFun (vecMul_vecMul (vec p b) A B) j

omit [DecidableEq D] in
theorem pull_add (A B : Matrix D D R) (c d : R) (p : Reg D R) :
    pull (A+B) (c+d) p = pull A c p + pull B d p := by
  funext ⟨b,j⟩
  cases j with
  | none => exact mul_add _ _ _
  | some j => exact congrFun (vecMul_add A B (vec p b)) j

@[simp] theorem pull_one (p : Reg D R) : pull 1 1 p = p := by
  funext ⟨b,j⟩
  cases j with
  | none => exact mul_one _
  | some j => exact congrFun (vecMul_one (vec p b)) j

omit [DecidableEq D] in
@[simp] theorem pull_zero (p : Reg D R) : pull 0 0 p = 0 := by
  funext ⟨b,j⟩
  cases j <;> simp [pull]

/-- Main labels transform by the inverse transpose, so in row
convention they multiply on the right by the inverse. -/
def labels : GL D R →* Equiv.Perm (Pair D R) where
  toFun B := {
    toFun p := (p.1,pull ↑B⁻¹ 1 p.2)
    invFun p := (p.1,pull ↑B 1 p.2)
    left_inv p := by simp [pull_mul]
    right_inv p := by simp [pull_mul] }
  map_one' := by apply Equiv.ext; intro p; simp
  map_mul' A B := by apply Equiv.ext; intro p; simp [_root_.mul_inv_rev,pull_mul]

theorem labels_apply (B : GL D R) (p : Pair D R) :
    labels B p = (p.1,pull ↑B⁻¹ 1 p.2) := rfl

theorem labels_inv_apply (B : GL D R) (p : Pair D R) :
    (labels B)⁻¹ p = (p.1,pull ↑B 1 p.2) := rfl

/-- Primal addition from external to main subtracts the transposed
block from the external labels. Its inverse adds that block. -/
def shear (A : Matrix D D R) (c : R) : Equiv.Perm (Pair D R) where
  toFun p := (p.1 - pull A c p.2,p.2)
  invFun p := (p.1 + pull A c p.2,p.2)
  left_inv _ := by simp
  right_inv _ := by simp

omit [DecidableEq D] in
theorem shear_apply (A : Matrix D D R) (c : R) (p : Pair D R) :
    shear A c p = (p.1 - pull A c p.2,p.2) := rfl

omit [DecidableEq D] in
theorem shear_inv_apply (A : Matrix D D R) (c : R) (p : Pair D R) :
    (shear A c)⁻¹ p = (p.1 + pull A c p.2,p.2) := rfl

omit [DecidableEq D] in
@[simp] theorem shear_zero : shear (0 : Matrix D D R) 0 = 1 := by
  apply Equiv.ext
  intro p
  simp [shear_apply]

omit [DecidableEq D] in
theorem shear_mul (A B : Matrix D D R) (c d : R) :
    shear A c * shear B d = shear (A+B) (c+d) := by
  apply Equiv.ext
  intro p
  simp [shear_apply,pull_add,sub_sub,add_comm]

theorem labels_shear (B : GL D R) (A : Matrix D D R) (c : R) :
    labels B * shear A c * (labels B)⁻¹ = shear ((B : Matrix D D R)*A) c := by
  apply Equiv.ext
  intro p
  simp only [Equiv.Perm.mul_apply,labels_apply,labels_inv_apply,shear_apply,pull_mul,
    one_mul,Units.mul_inv,pull_one]

end
end ZilberPink.CauchyGate.WireProgram

namespace ZilberPink.CauchyGate.WireProgram

open Matrix Trace
noncomputable section
variable {D R : Type} [Fintype D] [DecidableEq D] [CommRing R]

variable {F T : Type} [Group F] [Fintype T]

/-- Prepending one word to the basis expressions acts by left
multiplication on the full column matrix. -/
theorem basis_translate (X : Pointed F D R) (α : F →* F) (a : F)
    (e : D) (w : T → F) (b : D → T → R) :
    basisMatrix e (fun j => a * w j) b X α = X.P (α a) * basisMatrix e w b X α := by
  ext i j
  change (∑ t, b j t • X.P (α (a*w t))) i e =
    (X.P (α a) * (∑ t, b j t • X.P (α (w t)))) i e
  simp only [map_mul,Finset.mul_sum,mul_smul_comm]

def shifted (X : Pointed F D R) (α : F →* F) (C : GL D R) (a : F) : GL D R :=
  ((Group.isUnit (α a)).map X.P).unit * C

theorem shifted_val (X : Pointed F D R) (α : F →* F) (C : GL D R) (a : F) :
    (shifted X α C a : Matrix D D R) = X.P (α a) * (C : Matrix D D R) := by
  rw [shifted,Units.val_mul,IsUnit.unit_spec]

theorem shifted_row (X : Pointed F D R) (α : F →* F) (C : GL D R) (a : F) :
    X.row ᵥ* (shifted X α C a : Matrix D D R) =
      (rebase X α C).row ᵥ* (rebase X α C).P a := by
  rw [shifted_val]
  change X.row ᵥ* (X.P (α a) * (C : Matrix D D R)) =
    (X.row ᵥ* (C : Matrix D D R)) ᵥ* ((↑C⁻¹ : Matrix D D R) * X.P (α a) * (C : Matrix D D R))
  rw [vecMul_vecMul,← mul_assoc,← mul_assoc,Units.mul_inv,one_mul]

variable {S : Type} [CommRing S]

def reduce (r : R →+* S) : GL D R →* GL D S := Units.map r.mapMatrix.toMonoidHom

theorem reduce_val (r : R →+* S) (B : GL D R) :
    (reduce r B : Matrix D D S) = r.mapMatrix (B : Matrix D D R) := rfl

theorem reduce_row (r : R →+* S) (v : D → R) (B : GL D R) :
    (r ∘ v) ᵥ* (reduce r B : Matrix D D S) = r ∘ (v ᵥ* (B : Matrix D D R)) := by
  funext j
  change (∑ i, r (v i) * r ((B : Matrix D D R) i j)) = r (∑ i, v i * (B : Matrix D D R) i j)
  rw [map_sum]
  simp only [map_mul]

theorem reduce_columns (r : R →+* S) (X : Pointed F D R) (α : F →* F) (a : F)
    (e : D) (w : T → F) (b : D → T → R) (C : GL D R)
    (hC : (C : Matrix D D R) = basisMatrix e w b X α) (i j : D) :
    (reduce r (shifted X α C a) : Matrix D D S) i j =
      ∑ t, r (b j t) * r.mapMatrix (X.P (α (a*w t))) i e := by
  rw [reduce_val,shifted_val,hC,← basis_translate,basisMatrix_map]

end
end ZilberPink.CauchyGate.WireProgram

namespace ZilberPink.CauchyGate.WireProgram

open Matrix Trace
noncomputable section
variable {D R : Type} [Fintype D] [DecidableEq D] [CommRing R]

variable {F I T : Type} (τ : Equiv.Perm (Pair D R) →* Equiv.Perm I)

/-- In chronological order, traverse the inverse loop, add the
marked vector, then return along the positive loop. -/
def roundTrip (u : F) (A : Matrix D D R) : List (Instruction F I) :=
  [.inl (true,u),.inr (τ (shear A 0)),.inl (false,u)]

theorem eval_roundTrip (g : F → GL D R) (u : F) (A : Matrix D D R) :
    Program.eval (fun f => τ (labels (g f))) (roundTrip τ u A) =
      τ (shear ((g u : Matrix D D R)*A) 0) := by
  simp only [roundTrip,Program.eval_cons,Program.eval_nil,Program.letter,mul_one,
    ← map_inv τ,← map_mul τ,← mul_assoc,labels_shear]

/-- Perform the scalar addition once. Each indexed word needs
three instructions regardless of the number of replicas. -/
def code [Fintype T] (u : T → F) (A : T → Matrix D D R) : List (Instruction F I) :=
  .inr (τ (shear 0 1)) :: Finset.univ.toList.flatMap (fun j => roundTrip τ (u j) (A j))

omit [DecidableEq D] in
@[simp] theorem code_length [Fintype T] (u : T → F) (A : T → Matrix D D R) :
    (code τ u A).length = 1 + 3 * Fintype.card T := by
  have h (s : List T) : (s.flatMap (fun j => roundTrip τ (u j) (A j))).length = 3*s.length := by
    induction s with
    | nil => simp
    | cons j s ih => rw [List.flatMap_cons,List.length_append,ih];simp [roundTrip];omega
  simp only [code,List.length_cons,h,Finset.length_toList,Finset.card_univ,add_comm]

theorem eval_code [Fintype T] (g : F → GL D R) (u : T → F) (A : T → Matrix D D R) :
    Program.eval (fun f => τ (labels (g f))) (code τ u A) =
      τ (shear (∑ j, (g (u j) : Matrix D D R)*A j) 1) := by
  let e := fun f => τ (labels (g f))
  let H := fun j => (g (u j) : Matrix D D R)*A j
  have h (s : List T) : Program.eval e (s.flatMap (fun j => roundTrip τ (u j) (A j))) =
      τ (shear (s.map H).sum 0) := by
    induction s with
    | nil => simp
    | cons j s ih =>
      rw [List.flatMap_cons,Program.eval_append,ih,eval_roundTrip,← map_mul,shear_mul,
        zero_add,List.map_cons,List.sum_cons]
  rw [code,Program.eval_cons,Program.letter,h,Finset.sum_map_toList,← map_mul,shear_mul,
    zero_add,add_zero]

/-- Each external coefficient multiplies the same distinguished vector. -/
def seed (e : D) (b : D → R) : Matrix D D R := fun i j => if i = e then b j else 0

@[simp] theorem mul_seed (B : Matrix D D R) (e : D) (b : D → R) (i j : D) :
    (B * seed e b) i j = B i e * b j := by simp [Matrix.mul_apply,seed,mul_ite]

def weighted [Fintype T] (u : T → F) (e : D) (b : D → T → R) : List (Instruction F I) :=
  code τ u (fun a => seed e (fun j => b j a))

@[simp] theorem weighted_length [Fintype T] (u : T → F) (e : D) (b : D → T → R) :
    (weighted τ u e b).length = 1 + 3 * Fintype.card T := code_length ..

theorem eval_weighted [Fintype T] (g : F → GL D R) (u : T → F) (e : D) (b : D → T → R)
    (B : Matrix D D R) (hB : ∀ i j, B i j = ∑ a, b j a * (g (u a) : Matrix D D R) i e) :
    Program.eval (fun f => τ (labels (g f))) (weighted τ u e b) = τ (shear B 1) := by
  have he : (∑ a, (g (u a) : Matrix D D R)*seed e (fun j => b j a)) = B := by
    ext i j
    rw [hB,Matrix.sum_apply]
    exact Finset.sum_congr rfl fun a _ => by rw [mul_seed,mul_comm]
  rw [weighted,eval_code,he]

end
end ZilberPink.CauchyGate.WireProgram

namespace ZilberPink.CauchyGate.WireProgram

open Matrix Trace
noncomputable section
variable {D R : Type} [Fintype D] [DecidableEq D] [CommRing R]

/-- Multiplying the main row by the positive marked gate. -/
def rowShift (r : D → R) (p : Reg D R) : Reg D R :=
  fun i => p i + p (i.1,none) * i.2.elim 0 r

omit [Fintype D] [DecidableEq D] in
@[simp] theorem rowShift_scalar (r : D → R) (p : Reg D R) (b : Bool) :
    rowShift r p (b,none) = p (b,none) := by simp [rowShift]

omit [Fintype D] [DecidableEq D] in
theorem rowShift_vec (r : D → R) (p : Reg D R) (b : Bool) :
    vec (rowShift r p) b = vec p b + p (b,none) • r := rfl

omit [Fintype D] [DecidableEq D] in
theorem rowShift_cancel (r : D → R) (p : Reg D R) : rowShift r (rowShift (-r) p) = p := by
  funext ⟨b,j⟩
  cases j <;> simp [rowShift]

theorem rowShift_matrix (r : D → R) (p : Reg D R) :
    rowShift r p = p ᵥ* (1 + shearPart r) := by
  rw [vecMul_add,vecMul_one]
  funext ⟨b,j⟩
  change p (b,j) + p (b,none)*j.elim 0 r = p (b,j) + ∑ i, p i * shearPart r i (b,j)
  rw [Finset.sum_eq_single (b,none)]
  · simp [shearPart]
  · rintro ⟨c,k⟩ _ hn
    simp only [Prod.mk.injEq,ne_eq] at hn
    simp [shearPart,hn]
  · simp

omit [DecidableEq D] in
theorem pull_rowShift (A : Matrix D D R) (r : D → R) (p : Reg D R) :
    pull A 1 (rowShift r p) = rowShift (r ᵥ* A) (pull A 1 p) := by
  funext ⟨b,j⟩
  cases j with
  | none => simp [pull]
  | some j =>
    change (vec (rowShift r p) b ᵥ* A) j =
      (vec p b ᵥ* A) j + (p (b,none)*1) * (r ᵥ* A) j
    rw [rowShift_vec,add_vecMul,smul_vecMul,mul_one]
    rfl

/-- Inverse transpose of the primal covector addition. -/
def marked (r : D → R) : Equiv.Perm (Pair D R) where
  toFun p := (p.1,rowShift (-r) p.2)
  invFun p := (p.1,rowShift r p.2)
  left_inv p := by simp only [rowShift_cancel]
  right_inv p := by
    have h := rowShift_cancel (-r) p.2
    rw [neg_neg] at h
    simp only [h]

omit [Fintype D] [DecidableEq D] in
theorem marked_apply (r : D → R) (p : Pair D R) :
    marked r p = (p.1,rowShift (-r) p.2) := rfl

theorem marked_inv_apply (r : D → R) (p : Pair D R) :
    (marked r)⁻¹ p = (p.1,p.2 ᵥ* (1+shearPart r)) := by
  rw [← rowShift_matrix]
  rfl

/-- Only the main basis changes. The transformed covector is the
original covector evaluated on the new columns. -/
theorem rebase_marked (B : GL D R) (r : D → R) :
    (labels B)⁻¹ * marked r * labels B = marked (r ᵥ* (B : Matrix D D R)) := by
  apply Equiv.ext
  intro p
  simp only [Equiv.Perm.mul_apply,labels_apply,labels_inv_apply,marked_apply,pull_rowShift,
    neg_vecMul,pull_mul,one_mul,Units.inv_mul,pull_one]

theorem rebase_shear (B : GL D R) :
    (labels B)⁻¹ * shear (B : Matrix D D R) 1 * labels B = shear 1 1 := by
  simpa only [map_inv,inv_inv,Units.inv_mul] using labels_shear B⁻¹ (B : Matrix D D R) 1

end
end ZilberPink.CauchyGate.WireProgram

namespace ZilberPink.CauchyGate.WireProgram

open Matrix Trace
noncomputable section
variable {D R : Type} [Fintype D] [DecidableEq D] [CommRing R]

open Entropy

/-- Apply the same permutation independently to every replica. -/
def replicate (J : Type) {H : Type} : Equiv.Perm H →* Equiv.Perm (J → H) where
  toFun e := Equiv.piCongrRight (fun _ => e)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem replicate_apply (J : Type) {H : Type} (e : Equiv.Perm H) (p : J → H) (i : J) :
    replicate J e p i = e (p i) := rfl

theorem replicate_inv_apply (J : Type) {H : Type} (e : Equiv.Perm H) (p : J → H) (i : J) :
    (replicate J e)⁻¹ p i = e⁻¹ (p i) := rfl

variable {W J : Type} [Group W] {t s : ℕ}

theorem swap_readings (p : J → Pair D (Label t s)) (i : J) :
    let e := replicate J (shear (1 : Matrix D D (Label t s)) 1)
    upperLabels (e⁻¹ p i).1 = swapReading false (p i) ∧
      upperLabels (e p i).1 = swapReading true (p i) := by
  simp [replicate_apply,replicate_inv_apply,shear_apply,shear_inv_apply,swapReading]

/-- A reading pulls back along the inverse of the label permutation.
This gives the positive transpose in the marked entropy experiment. -/
theorem marked_reading (X : Pointed W D ℤ_[2]) (a : W) (p : J → Pair D (Label t s)) (i : J) :
    let e := replicate J (marked (red (t+s) ∘ (X.row ᵥ* X.P a)))
    upperLabels (e⁻¹ p i).2 = upperLabels ((p i).2 ᵥ* markedGate X a t s) := by
  simp only [replicate_inv_apply,marked_inv_apply,markedGate]

theorem marked_entropy (X : Pointed W D ℤ_[2]) (a : W) (ex : Reg D (Label t s)) :
    let e := marked (red (t+s) ∘ (X.row ᵥ* X.P a))
    uniformConditional (upperLabels (ι := Wire D) (t := t) (s := s))
      (fun p => upperLabels (e⁻¹ (ex,p)).2) = gateEntropy (markedGate X a t s) := by
  simp only [marked_inv_apply,markedGate,gateEntropy]

end
end ZilberPink.CauchyGate.WireProgram

namespace ZilberPink.CauchyGate.WireProgram

open Matrix Trace
noncomputable section
variable {D R : Type} [Fintype D] [DecidableEq D] [CommRing R]

open Entropy
variable {W F H T Γ : Type} [Group W] [Group F] [TopologicalSpace F]
  [Group Γ] [Fintype T] (M : Markings W F H D T Γ)
  (X : M.State) (a : W) (t s : ℕ)

abbrev States (D : Type) (t s n : ℕ) := Fin n → Pair D (Label t s)

/-- The same program is used throughout both packets. Word label
j means the based loop represented by a times the jth basis word. -/
def pointedCode (n : ℕ) : List (Instruction T (States D t s n)) :=
  weighted (replicate (Fin n)) id M.e (fun i j => red (t+s) (M.b i j))

@[simp] theorem pointedCode_length (n : ℕ) :
    (pointedCode M t s n).length = 1 + 3 * Fintype.card T := weighted_length ..

def pointedRow (n : ℕ) : Equiv.Perm (States D t s n) :=
  replicate (Fin n) (marked (red (t+s) ∘ X.full.row))

/-- This change of coordinates uses only the main register. -/
def columns (g : M.kernel) : GL D (Label t s) :=
  reduce (red (t+s)) (shifted X.full (M.subst g) (M.change g X) (M.ι a))

def renameMain (n : ℕ) (g : M.kernel) : Equiv.Perm (States D t s n) :=
  replicate (Fin n) (labels (columns M X a t s g))

theorem external_fixed (n : ℕ) (g : M.kernel) (p : States D t s n) (i : Fin n) :
    (renameMain M X a t s n g p i).1 = (p i).1 ∧
      ((renameMain M X a t s n g)⁻¹ p i).1 = (p i).1 := ⟨rfl,rfl⟩

theorem columns_row (g : M.kernel) :
    (red (t+s) ∘ X.full.row) ᵥ* (columns M X a t s g : Matrix D D _) =
      red (t+s) ∘ ((M.ordinary (g • X)).row ᵥ* (M.ordinary (g • X)).P a) := by
  rw [columns,reduce_row,shifted_row]
  rfl

/-- Evaluate the same weighted word expression at one packet.
Invertibility follows from the basis construction of the marking. -/
theorem eval_pointed (n : ℕ) (g : M.kernel) (U : T → GL D (Label t s))
    (hU : ∀ j, (U j : Matrix D D _) =
      (red (t+s)).mapMatrix (X.full.P (M.subst g (M.ι (a * M.w j))))) :
    Program.eval (fun j => replicate (Fin n) (labels (U j))) (pointedCode M t s n) =
      replicate (Fin n) (shear (columns M X a t s g : Matrix D D _) 1) := by
  apply eval_weighted
  intro i j
  simp only [id_eq,hU,map_mul M.ι]
  exact reduce_columns (red (t+s)) X.full (M.subst g) (M.ι a) M.e (M.ι ∘ M.w)
    M.b (M.change g X) (M.change_val g X) i j

/-- In the translated main basis the external shear is the identity
block. The covector is precisely the one used in markedGate. -/
theorem renamed_pair (n : ℕ) (g : M.kernel) :
    let p := renameMain M X a t s n g
    let B := columns M X a t s g
    let Y := M.ordinary (g • X)
    p⁻¹ * replicate (Fin n) (shear (B : Matrix D D _) 1) * p =
      replicate (Fin n) (shear (1 : Matrix D D (Label t s)) 1) ∧
    p⁻¹ * pointedRow M X t s n * p = replicate (Fin n) (marked (red (t+s) ∘ (Y.row ᵥ* Y.P a))) := by
  simp only [renameMain,pointedRow,← map_inv (replicate (Fin n)),← map_mul (replicate (Fin n)),
    rebase_shear,rebase_marked,columns_row, and_self]

end
end ZilberPink.CauchyGate.WireProgram

namespace ZilberPink.CauchyGate.WireProgram

open Matrix Trace
noncomputable section
variable {D R : Type} [Fintype D] [DecidableEq D] [CommRing R]

open Entropy
variable {W F H T Γ : Type} [Group W] [Group F] [TopologicalSpace F]
  [Group Γ] [Fintype T] (M : Markings W F H D T Γ)
  (X : M.State) (a : W) (t s n : ℕ) (g : M.kernel)

/-- The covector gate is a fixed permutation instruction. -/
def combined : List (Instruction T (States D t s n)) :=
  .inr (pointedRow M X t s n) :: pointedCode M t s n

theorem combined_length : (combined M X t s n).length = 2 + 3 * Fintype.card T := by
  simp only [combined,List.length_cons,pointedCode_length];omega

theorem eval_combined (u : T → Equiv.Perm (States D t s n)) :
    Program.eval u (combined M X t s n) =
      pointedRow M X t s n * Program.eval u (pointedCode M t s n) := by
  rw [combined,Program.eval_cons,Program.letter]

/-- Actual ideal targets of the two blocks, after changing only the
main labels. A reading uses the inverse permutation. -/
theorem renamed_readings (u : T → Equiv.Perm (States D t s n))
    (hu : Program.eval u (pointedCode M t s n) =
      replicate (Fin n) (shear (columns M X a t s g : Matrix D D _) 1))
    (z : States D t s n) (i : Fin n) :
    let p := renameMain M X a t s n g
    let E := p⁻¹ * Program.eval u (pointedCode M t s n) * p
    let G := p⁻¹ * pointedRow M X t s n * p
    let Y := M.ordinary (g • X)
    let r := red (t+s) ∘ (Y.row ᵥ* Y.P a)
    upperLabels (E⁻¹ z i).1 = swapReading false (z i) ∧
    upperLabels (E z i).1 = swapReading true (z i) ∧
    upperLabels (G⁻¹ z i).2 = readShear r (z i).2 ∧
    ((G*E)⁻¹ z i).1 = (z i).1 + (z i).2 ᵥ* markedGate Y a t s ∧
    ((G*E⁻¹)⁻¹ z i).1 = (z i).1 - (z i).2 ᵥ* markedGate Y a t s := by
  obtain ⟨hE,hG⟩ := renamed_pair M X a t s n g
  dsimp only
  rw [hu,hE,hG]
  obtain ⟨h₁,h₂⟩ := swap_readings z i
  refine ⟨h₁,h₂,marked_reading (M.ordinary (g • X)) a z i,?_⟩
  simp only [_root_.mul_inv_rev,inv_inv,Equiv.Perm.mul_apply,replicate_apply,
    replicate_inv_apply,shear_apply,shear_inv_apply,marked_inv_apply,pull_one,markedGate,and_self]

end
end ZilberPink.CauchyGate.WireProgram

namespace ZilberPink.CauchyGate.WireProgram

open Matrix Trace
noncomputable section
variable {D R : Type} [Fintype D] [DecidableEq D] [CommRing R]

open Entropy
variable {W H T Γ : Type} [Group W] [Group Γ] [Fintype T] {r : ℕ}
  (M : Markings W (Completion W) H (Fin r) T Γ)
  (X : M.State) (Y : Pointed W (Fin r) ℤ)
  (hι : M.ι = eta W) (hX : M.ordinary X = Trace.reduce (Int.castRingHom ℤ_[2]) Y)

include hι hX in
/-- Identifying the ordinary integral marking identifies the
completed matrices at every arithmetic substitution. -/
theorem full_integral : X.full.P = completedMatrices Y.P := by
  apply DFunLike.coe_injective
  refine (dense_eta W).equalizer X.continuous (completedMatrices_continuous Y.P) ?_
  funext w
  change X.full.P (eta W w) = completedMatrices Y.P (eta W w)
  rw [completedMatrices_eta,← hι]
  exact congrArg (fun Z : Pointed W (Fin r) ℤ_[2] => Z.P w) hX

include hX in
theorem row_integral (t s n : ℕ) :
    pointedRow M X t s n =
      replicate (Fin n) (marked (fun i => (Y.row i : Label t s))) := by
  have h := congrArg Pointed.row hX
  change X.full.row = fun i => (Y.row i : ℤ_[2]) at h
  rw [pointedRow,h]
  simp only [Function.comp_def,map_intCast]

theorem code_integral (t s n : ℕ) (b : Fin r → T → ℤ)
    (hb : M.b = fun i j => (b i j : ℤ_[2])) :
    pointedCode M t s n =
      weighted (replicate (Fin n)) id M.e (fun i j => (b i j : Label t s)) := by
  simp only [pointedCode,hb,map_intCast]

include hι hX in
theorem eval_integral (a : W) (t s n : ℕ) (g : M.kernel) (U : T → GL (Fin r) (Label t s))
    (hU : ∀ j, U j =
      LevelReturn.matrices Y.P (t+s) (M.α (g:Γ)⁻¹ (eta W (a * M.w j)))) :
    Program.eval (fun j => replicate (Fin n) (labels (U j))) (pointedCode M t s n) =
      replicate (Fin n) (shear (columns M X a t s g : Matrix (Fin r) (Fin r) _) 1) := by
  apply eval_pointed
  intro j
  rw [hU,full_integral M X Y hι hX,hι]
  rfl

end
end ZilberPink.CauchyGate.WireProgram

namespace ZilberPink.CauchyGate.WireProgram

open Matrix Entropy

noncomputable def action {D : Type} [Fintype D] [DecidableEq D] {t s : ℕ}
    (G : Subgroup (GL D (Label t s))) (n : ℕ) : G →* Equiv.Perm (States D t s n) :=
  (replicate (Fin n)).comp (labels.comp G.subtype)

end ZilberPink.CauchyGate.WireProgram

namespace ZilberPink.Coordinates.AffineLine

open CauchyGate CauchyGate.WireProgram ArithmeticFrame RiemannCover PathCover
  FrameTaylor Trace Entropy Matrix
noncomputable section
variable {P : Finset ℂ} {H T : Type} [Fintype T] {r l : ℕ}

/-- A single set of parameters for one word works at every dyadic
level and at every oriented embedding from the marking kernel. -/
def PointedPrograms (x : Space P) (Y : Pointed ((model P).Loops x) (Fin l) ℤ)
    (B : Markings ((model P).Loops x) (Completion ((model P).Loops x))
      H (Fin l) T (galoisGroup (planePoint x))) (X : B.State) (a : (model P).Loops x) : Prop :=
    ∃ (K : FieldOfConstants) (_ : NumberField K) (p u : Finset K) (δ : ℝ) (m b : ℕ),
      0 < δ ∧ 0 < m ∧ ∀ t s : ℕ, 0 < t+s →
        let R := (planeLevel x Y.P (t+s)).comp (eta _)
        ∃ (d : ℕ) (M : Model P d) (_ : PathConnectedSpace M.Ω) (h : M.IsArithmetic)
          (D : Deck M R.range) (y : M.layer (planePoint x)) (A : Frame D h)
          (v : T → List M.Ω),
          Program.Estimates A y.val v δ m b p u (JetBound.levelCost l (t+s)) ∧
          ∀ (g : B.kernel) (σ : baseAut (planePoint x)), Extends σ.val g.val.val →
            σ.val Complex.I = Complex.I → ∃ f : Reading M y.val v δ m, f.σ = σ.val ∧
              ∀ n, Program.eval (fun j => action R.range n (f.label D j)) (pointedCode B t s n) =
                replicate (Fin n) (shear (columns B X a t s g : Matrix (Fin l) (Fin l) _) 1)

/-- The loop-add-return program has the prescribed ideal shear at
every oriented reading from the marking kernel. The same arithmetic
cover, frame and vertex lists serve all replicas. -/
theorem pointed_programs (x : Space P) (hP : ∀ z ∈ P, IsAlgebraic ℚ z)
    (hx : IsAlgebraic ℚ (planePoint x).val)
    (ρ : (model P).Loops x →* Matrix (Fin r) (Fin r) ℤ)
    (Y : Pointed ((model P).Loops x) (Fin l) ℤ)
    (B : Markings ((model P).Loops x) (Completion ((model P).Loops x))
      H (Fin l) T (galoisGroup (planePoint x))) (X : B.State)
    (hι : B.ι = eta _) (hα : B.α = galoisAction hP hx)
    (hX : B.ordinary X = Trace.reduce (Int.castRingHom ℤ_[2]) Y)
    (hρ : ∀ a, coefficient Y B.e a = (ρ a).trace) (a : (model P).Loops x) :
    PointedPrograms x Y B X a := by
  obtain ⟨K,hK,p,u,δ,m,b,hδ,hm,hc⟩ := trace_programs x hP hx (fun j => a * B.w j)
  haveI := hK
  refine ⟨K,hK,p,u,δ,m,b,hδ,hm,?_⟩
  intro t s hs R
  obtain ⟨d,M,hM,h,D,y,A,v,hb,H⟩ := hc ρ Y B.e hρ (t+s) hs
  haveI := hM
  refine ⟨d,M,hM,h,D,y,A,v,hb,fun g σ hσ hi => ?_⟩
  obtain ⟨f,hf,hf'⟩ := H g.val σ hσ hi
  refine ⟨f,hf,fun n => eval_integral B X Y hι hX a t s n g (fun j => (f.label D j).val) ?_⟩
  intro j
  rw [hα]
  exact (hf' j).1

end
end ZilberPink.Coordinates.AffineLine

namespace ZilberPink.Coordinates.AffineLine

open Set RiemannCover Trace Module
noncomputable section
variable {P : Finset ℂ} (hP : ∀ a ∈ P, IsAlgebraic ℚ a) {x : Space P}
  (hx : IsAlgebraic ℚ (planePoint x).val) {r : ℕ} (V : Variation (model P) r)

/-- A positive-rank variation has a single integral pointed marking
on which every word admits the two arithmetic programs. The basis
starts with the identity of the integral monodromy order. -/
theorem exists_pointed_programs (hr : 0 < r) :
    let W := (model P).Loops x
    ∃ (D : V.SquareSpan x (smooth P)) (L : Basis (Fin D.s) ℤ (V.loopOrder x))
      (S T : Finset W) (B : Markings W (Completion W) S (Fin D.s) T (galoisGroup (planePoint x)))
      (X : B.State) (b : Fin D.s → T → ℤ),
      B.ι = eta W ∧ B.α = galoisAction hP hx ∧ B.u = Subtype.val ∧ B.w = Subtype.val ∧
      B.e.val = 0 ∧ L B.e = 1 ∧ B.b = (fun i j => (b i j : ℤ_[2])) ∧
      B.ordinary X = Trace.reduce (Int.castRingHom ℤ_[2]) (D.orderPointed L) ∧
      (Trace.gram (B.ordinary X) B.w B.b).det ≠ 0 ∧
      ∀ a, PointedPrograms x (D.orderPointed L) B X a := by
  classical
  obtain ⟨D⟩ := V.squareSpan_smooth (smooth P) x
  obtain ⟨L,i,h₀,hi⟩ := D.exists_orderBasis_first hr
  obtain ⟨U,hU,hu⟩ := Group.fg_iff.mp ((model P).fundamental_fg (smooth P) ((model P).point x))
  let S := hu.toFinset
  have hs : Subgroup.closure (range (Subtype.val : S → (model P).Loops x)) = ⊤ := by
    simpa [S] using hU
  obtain ⟨T,b,B,X,hι,hs',hα,he,hw,hb,_,hX,hd,_⟩ :=
    D.exists_order_markings L hi _ hs (galoisAction hP hx) (galoisAction_apply_continuous hP hx)
  refine ⟨D,L,S,T,B,X,b,hι,hα,hs',hw,he.symm ▸ h₀,he.symm ▸ hi,hb,hX,hd,fun a => ?_⟩
  exact pointed_programs x hP hx (V.integerPiMatrices x) (D.orderPointed L) B X hι hα hX
    (D.orderPointed_coefficient L (he.symm ▸ hi)) a

end
end ZilberPink.Coordinates.AffineLine
