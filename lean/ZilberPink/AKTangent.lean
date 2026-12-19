import ZilberPink.AKTest
import ZilberPink.ATEntries
import Mathlib.Algebra.Algebra.Rat

/-!
# Tangent vectors over a coefficient field

Every rational tangent vector remains tangent after
extension. Conversely, taking any rational coordinate
functional of a tangent vector gives a rational tangent.
-/

namespace ZilberPink.Arithmetic

open Set MvPolynomial

variable {r : ℕ}

def castSet (K : Type*) [Field K] [CharZero K] (S : Set (Square ℚ r)) : Set (Square K r) :=
  (fun B => B.map (algebraMap ℚ K)) '' S

variable {K : Type*} [Field K] [CharZero K] {S : Set (Square ℚ r)}

private theorem map_entries_one :
    algebraMap ℚ K ∘ entries (1 : Square ℚ r) = entries (1 : Square K r) := by
  change entries ((1 : Square ℚ r).map (algebraMap ℚ K)) = _
  rw [Matrix.map_one _ (map_zero _) (map_one _)]

private theorem eval_castSet (p : MvPolynomial (Fin (r*r)) ℚ) (hp : ∀ T ∈ S, eval (entries T) p = 0) :
    ∀ T ∈ castSet K S, eval (entries T) (p.map (algebraMap ℚ K)) = 0 := by
  rintro _ ⟨A, ha, rfl⟩
  change eval (algebraMap ℚ K ∘ entries A) _ = 0
  rw [eval_map, ← eval₂_comp, hp A ha, map_zero]

theorem Tangent.map_functional {A : Square K r} (h : Tangent K (castSet K S) A) (f : K →ₗ[ℚ] ℚ) :
    Tangent ℚ S (A.map f) := by
  refine tangent_iff_entries.mpr fun p hp => ?_
  have he := tangent_iff_entries.mp h _ (eval_castSet p hp)
  change diffTest p _ (f ∘ entries A) = 0
  rw [diffTest_apply_linear, map_entries_one, he, map_zero]

theorem tangent_map_iff (A : Square ℚ r) :
    Tangent K (castSet K S) (A.map (algebraMap ℚ K)) ↔ Tangent ℚ S A := by
  constructor
  · intro h
    refine tangent_iff_entries.mpr fun p hp => ?_
    apply (algebraMap ℚ K).injective
    rw [map_zero, ← diffTest_map_field, map_entries_one]
    exact tangent_iff_entries.mp h _ (eval_castSet p hp)
  intro h
  refine tangent_iff_entries.mpr fun p hp => ?_
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro f
  obtain ⟨q, he, hd⟩ := exists_diffTest_of_linear f p
  have hq : ∀ B ∈ S, eval (entries B) q = 0 := by
    intro B hB
    rw [he]
    change f (eval (entries (B.map (algebraMap ℚ K))) p) = 0
    rw [hp _ ⟨B, hB, rfl⟩, map_zero]
  have hh := tangent_iff_entries.mp h q hq
  rwa [hd, map_entries_one] at hh

end ZilberPink.Arithmetic
