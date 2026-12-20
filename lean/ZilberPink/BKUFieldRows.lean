import ZilberPink.CoefficientMotionDerivative

/-!
# A span bound for covariant derivatives of one row
-/

namespace ZilberPink.Coordinates.CovariantRow

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix Module
variable {m n r : ℕ}

/-- The Leibniz term accounts for arbitrary complex coefficients of
linear dependence. The field derivations need not commute. -/
structure Frame (m r : ℕ) where
  δ : Fin m → ArithmeticDerivation
  A : Fin m → Mat r

namespace Frame

variable (F : Frame m r)

def act (i : Fin m) (a : Vec r) : Vec r :=
  (F.δ i ∘ a) + (F.A i)ᵀ.mulVec a

theorem act_zero (i : Fin m) : F.act i 0 = 0 := by
  ext j
  simp [act]

theorem act_add (i : Fin m) (a b : Vec r) : F.act i (a+b) = F.act i a + F.act i b := by
  unfold act
  rw [Matrix.mulVec_add]
  ext j
  simp only [Pi.add_apply,Function.comp_apply,map_add]
  ring

theorem act_smul (i : Fin m) (c : ℂ) (a : Vec r) :
    F.act i (c • a) = F.δ i c • a + c • F.act i a := by
  unfold act
  rw [Matrix.mulVec_smul]
  ext j
  simp only [Pi.add_apply,Function.comp_apply,Pi.smul_apply,smul_eq_mul,(F.δ i).leibniz]
  ring

def word (a : Vec r) : List (Fin m) → Vec r
  | [] => a
  | i::l => F.act i (word a l)

def rows (a : Vec r) (k : ℕ) : Submodule ℂ (Vec r) :=
  Submodule.span ℂ (F.word a '' {l | l.length < k})

theorem rows_mono (a : Vec r) : Monotone (F.rows a) :=
  fun _ _ h => Submodule.span_mono (image_mono (fun _ h' => lt_of_lt_of_le h' h))

theorem mem_rows (a : Vec r) {k : ℕ} (l : List (Fin m)) (hl : l.length < k) :
    F.word a l ∈ F.rows a k := Submodule.subset_span ⟨l,hl,rfl⟩

theorem act_mem (i : Fin m) {a b : Vec r} {k : ℕ} (h : b ∈ F.rows a k) :
    F.act i b ∈ F.rows a (k+1) := by
  induction h using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨l,hl,rfl⟩ := hb
    exact F.mem_rows a (i::l) (Nat.succ_lt_succ hl)
  | zero => rw [F.act_zero]; exact Submodule.zero_mem _
  | add b c _ _ hb hc => rw [F.act_add]; exact Submodule.add_mem _ hb hc
  | smul c b h hb =>
    rw [F.act_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (F.rows_mono a (Nat.le_succ k) h))
      (Submodule.smul_mem _ _ hb)

theorem mem_of_stable (a : Vec r) {k : ℕ} (he : F.rows a k = F.rows a (k+1)) (l : List (Fin m)) :
    F.word a l ∈ F.rows a k := by
  induction l with
  | nil => rw [he]; exact F.mem_rows a [] (Nat.zero_lt_succ k)
  | cons i l ih => rw [he]; exact F.act_mem i ih

/-- Orders strictly less than the rank suffice, including rank zero. -/
theorem mem_short (a : Vec r) (l : List (Fin m)) : F.word a l ∈ F.rows a r := by
  by_contra h
  have hd (k : ℕ) (hk : k ≤ r+1) : k ≤ finrank ℂ (F.rows a k) := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have he : F.rows a k ≠ F.rows a (k+1) := fun he =>
        h (F.rows_mono a (by omega) (F.mem_of_stable a he l))
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne (F.rows_mono a (Nat.le_succ k)) he)))
  have hb : finrank ℂ (F.rows a (r+1)) ≤ r := by simpa [Vec] using (F.rows a (r+1)).finrank_le
  exact Nat.not_succ_le_self r ((hd (r+1) le_rfl).trans hb)

end Frame

end
end ZilberPink.Coordinates.CovariantRow
