import ZilberPink.TannakianFinite
import ZilberPink.AOStabilizer
import Mathlib.RingTheory.Noetherian.Basic

/-!
# The algebra of matrix coefficients and inverse matrix coefficients
-/

namespace ZilberPink.Tannakian

open Set Arithmetic
noncomputable section

variable {G B K : Type} [Group G] {r s t u : ℕ}

abbrev Index (r : ℕ) := Bool × Fin r × Fin r

def entry [CommRing K] (ρ : G →* Square K r) (i : Index r) (x : G) : K :=
  ρ (if i.1 then x else x⁻¹) i.2.1 i.2.2

variable [Field K]

def coefficients (ρ : G →* Square K r) : Subalgebra K (G → K) :=
  Algebra.adjoin K (range (entry ρ))

theorem entry_mem (ρ : G →* Square K r) (i : Index r) : entry ρ i ∈ coefficients ρ :=
  Algebra.subset_adjoin (mem_range_self i)

omit [Group G] in
theorem sandwich_mem (W : Submodule K (G → K)) (A : G → Matrix (Fin s) (Fin t) K)
    (h : ∀ i j, (fun g => A g i j) ∈ W) (P : Matrix (Fin r) (Fin s) K)
    (Q : Matrix (Fin t) (Fin u) K) (i : Fin r) (j : Fin u) :
    (fun g => (P * A g * Q) i j) ∈ W := by
  have he : (fun g => (P * A g * Q) i j) =
      ∑ l, Q l j • ∑ k, P i k • (fun g => A g k l) := by
    funext g
    simp only [Matrix.mul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [he]
  exact W.sum_mem fun l _ => W.smul_mem _ (W.sum_mem fun k _ => W.smul_mem _ (h k l))

theorem trace_mem (W : Submodule K (G → K)) (ρ : G →* Square K r)
    (h : ∀ i j, (fun g => ρ g i j) ∈ W) : matrixTrace ρ ∈ W := by
  have he : matrixTrace ρ = ∑ i, fun g => ρ g i i := by
    funext g
    rw [Finset.sum_apply]
    rfl
  rw [he]
  exact W.sum_mem fun i _ => h i i

theorem fg_orbit_adjoin (α : B → MulAut G) {S : Set (G → K)}
    (hS : ∀ f ∈ S, (Submodule.span K (traceOrbit α f)).FG) {χ : G → K}
    (h : χ ∈ Algebra.adjoin K S) : (Submodule.span K (traceOrbit α χ)).FG := by
  induction h using Algebra.adjoin_induction with
  | mem f hf => exact hS f hf
  | algebraMap c =>
    apply Submodule.fg_span
    refine (finite_singleton (fun _ : G => c)).subset ?_
    rintro _ ⟨b,rfl⟩
    rfl
  | add f g _ _ hf hg =>
    refine (hf.sup hg).of_le (Submodule.span_le.mpr ?_)
    rintro _ ⟨b,rfl⟩
    exact Submodule.add_mem_sup (Submodule.subset_span (mem_range_self b))
      (Submodule.subset_span (mem_range_self b))
  | mul f g _ _ hf hg =>
    refine (hf.mul hg).of_le (Submodule.span_le.mpr ?_)
    rintro _ ⟨b,rfl⟩
    exact Submodule.mul_mem_mul (Submodule.subset_span (mem_range_self b))
      (Submodule.subset_span (mem_range_self b))

end
end ZilberPink.Tannakian
