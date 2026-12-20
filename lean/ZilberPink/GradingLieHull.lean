import ZilberPink.GradingLieNormalizer

/-!
# Closing a space of matrices under commutators in at most the ambient dimension
-/

namespace ZilberPink.Coordinates.GradingLie

open Function Set Filter
open scoped Topology
noncomputable section

open Module
variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {B : Mat r} {R : Submodule ℂ (Mat r)}

def step (R : Submodule ℂ (Mat r)) : Submodule ℂ (Mat r) :=
  R ⊔ Submodule.span ℂ {Z | ∃ X ∈ R, ∃ Y ∈ R, Z = X*Y-Y*X}

def tower (R : Submodule ℂ (Mat r)) : ℕ → Submodule ℂ (Mat r)
  | 0 => R
  | n+1 => step (tower R n)

def hull (R : Submodule ℂ (Mat r)) := tower R (r*r)

theorem step_le {U : Submodule ℂ (Mat r)} (h : R ≤ U)
    (hx : ∀ X ∈ R, ∀ Y ∈ R, X*Y-Y*X ∈ U) : step R ≤ U := by
  refine sup_le h (Submodule.span_le.mpr ?_)
  rintro _ ⟨X,hX,Y,hY,rfl⟩
  exact hx _ hX _ hY

theorem bracket_step {X Y : Mat r} (h : X ∈ R) (k : Y ∈ R) : X*Y-Y*X ∈ step R :=
  Submodule.mem_sup_right (Submodule.subset_span ⟨X,h,Y,k,rfl⟩)

theorem rational_step (h : RationalSpace R) : RationalSpace (step R) := by
  have he : step R ≤ rationalCore (step R) := by
    apply step_le (U:=rationalCore (step R)) (fun X hx σ => Submodule.mem_sup_left (h σ X hx))
    intro X hx Y hy σ
    change σ.mapMatrix (X*Y-Y*X) ∈ step R
    rw [map_sub,map_mul,map_mul]
    exact bracket_step (h σ X hx) (h σ Y hy)
  exact fun σ X hx => he hx σ

theorem rational_hull (h : RationalSpace R) : RationalSpace (hull R) := by
  suffices ∀ n, RationalSpace (tower R n) from this _
  intro n
  induction n with
  | zero => exact h
  | succ n ih => exact rational_step ih

theorem hull_le {U : Submodule ℂ (Mat r)} (h : R ≤ U) (hc : Closed U) : hull R ≤ U := by
  suffices ∀ n, tower R n ≤ U from this _
  intro n
  induction n with
  | zero => exact h
  | succ n ih => exact step_le ih (fun _ hx _ hy => hc _ (ih hx) _ (ih hy))

variable (R)

theorem tower_succ (n : ℕ) : tower R n ≤ tower R (n+1) := le_sup_left

theorem le_hull : R ≤ hull R :=
  monotone_nat_of_le_succ (tower_succ R) (Nat.zero_le (r*r))

theorem closed_hull : Closed (hull R) := by
  have h (n : ℕ) (h : tower R n ≠ tower R (n+1)) :
      n+1 ≤ finrank ℂ (tower R (n+1)) := by
    induction n with
    | zero => exact Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt
        (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (tower_succ R 0) h)))
    | succ n ih =>
      have hk : tower R n ≠ tower R (n+1) := fun he => h (congrArg step he)
      exact Nat.succ_le_of_lt ((ih hk).trans_lt
        (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (tower_succ R (n+1)) h)))
  have he : hull R = step (hull R) := by
    by_contra hn
    have hd := h (r*r) hn
    have hk := Submodule.finrank_le (tower R (r*r+1))
    have ht : finrank ℂ (Mat r) = r*r := by simp [Mat,Module.finrank_matrix]
    omega
  intro X hx Y hy
  rw [he]
  exact bracket_step hx hy

end
end ZilberPink.Coordinates.GradingLie
