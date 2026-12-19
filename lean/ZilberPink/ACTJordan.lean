import ZilberPink.ACTChains
import ZilberPink.ComplexRational
import ZilberPink.Hodge

/-!
# Rational Jordan chains in complex coordinates

For a nilpotent rational matrix choose chains over the rationals.
They still span after extension to the complex numbers. The sum
of their lengths proves independence over the complex numbers.
-/

namespace ZilberPink.Coordinates

open Module

variable {r : ℕ} {N : Mat r}

namespace Chains

private def castVec (v : Fin r → ℚ) : Vec r := fun i => (v i : ℂ)

private theorem cast_span {I : Type} (v : I → Fin r → ℚ)
    (h : ⊤ ≤ Submodule.span ℚ (Set.range v)) :
    ⊤ ≤ Submodule.span ℂ (Set.range (castVec ∘ v)) := by
  let U := Submodule.span ℂ (Set.range (castVec ∘ v))
  have hh (x : Fin r → ℚ) : castVec x ∈ U := by
    have hx := h (show x ∈ (⊤ : Submodule ℚ _) from Submodule.mem_top)
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      exact Submodule.subset_span ⟨i,rfl⟩
    | zero =>
      rw [show castVec 0 = 0 by ext; simp [castVec]]
      exact U.zero_mem
    | add y z _ _ hy hz =>
      rw [show castVec (y+z) = castVec y + castVec z by ext; simp [castVec]]
      exact U.add_mem hy hz
    | smul c y _ hy =>
      rw [show castVec (c • y) = (c : ℂ) • castVec y by ext; simp [castVec]]
      exact U.smul_mem _ hy
  rw [← (Pi.basisFun ℂ (Fin r)).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have he : Pi.basisFun ℂ (Fin r) i = castVec (Pi.single i 1) := by
    ext j
    by_cases h : j = i <;> simp [castVec,Pi.single_apply,h]
  rw [he]
  exact hh _

end Chains

open Chains

theorem exists_rational_chains (hN : ∀ i j, ∃ q : ℚ, (q : ℂ) = N i j) (hn : IsNilpotent N) :
    ∃ (k : ℕ) (l : Fin k → ℕ) (v : Fin k → Vec r),
      (∀ i j, ∃ q : ℚ, (q : ℂ) = v i j) ∧
      (∀ i, (N^(l i+1)).mulVec (v i) = 0) ∧
      LinearIndependent ℂ (fun s : Σ i, Fin (l i+1) => (N^s.2.val).mulVec (v s.1)) ∧
      Submodule.span ℂ (Set.range (fun s : Σ i, Fin (l i+1) => (N^s.2.val).mulVec (v s.1))) = ⊤ := by
  classical
  choose a ha using hN
  let A : Matrix (Fin r) (Fin r) ℚ := a
  let c := algebraMap ℚ ℂ
  have he : c.mapMatrix A = N := Matrix.ext ha
  have hp (j : ℕ) : c.mapMatrix (A^j) = N^j := by rw [map_pow,he]
  have hA : IsNilpotent A := by
    obtain ⟨j,hj⟩ := hn
    refine ⟨j,Matrix.ext fun i k => c.injective ?_⟩
    change c.mapMatrix (A^j) i k = c 0
    rw [hp,hj,map_zero]
    rfl
  have hm (v : Fin r → ℚ) (j : ℕ) : (N^j).mulVec (castVec v) = castVec ((A^j).mulVec v) := by
    rw [← hp]
    exact funext fun i => (c.map_mulVec _ v i).symm
  obtain ⟨k,l,v,hv,hcard,hspan⟩ := exists_chains A hA ⊤ (fun _ _ => Submodule.mem_top)
  let w := castVec ∘ v
  have hw : vectors N l w = castVec ∘ vectors A l v := funext fun s => hm _ _
  have htop : ⊤ ≤ Submodule.span ℂ (Set.range (vectors N l w)) := by
    rw [hw]
    exact cast_span _ hspan
  have hsize : Fintype.card (Σ i, Fin (l i+1)) = finrank ℂ (Vec r) := by
    simpa [Fintype.card_sigma] using hcard
  refine ⟨k,l,w,fun i j => ⟨v i j,rfl⟩,?_,linearIndependent_of_top_le_span_of_card_eq_finrank htop hsize,top_unique htop⟩
  intro i
  change (N^(l i+1)).mulVec (castVec (v i)) = 0
  rw [hm,hv i]
  ext j
  simp [castVec]

theorem exists_rational_chains_of_fixed (hN : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N) (hn : IsNilpotent N) :
    ∃ (k : ℕ) (l : Fin k → ℕ) (v : Fin k → Vec r),
      (∀ i j, ∃ q : ℚ, (q : ℂ) = v i j) ∧
      (∀ i, (N^(l i+1)).mulVec (v i) = 0) ∧
      LinearIndependent ℂ (fun s : Σ i, Fin (l i+1) => (N^s.2.val).mulVec (v s.1)) ∧
      Submodule.span ℂ (Set.range (fun s : Σ i, Fin (l i+1) => (N^s.2.val).mulVec (v s.1))) = ⊤ :=
  exists_rational_chains (fun i j => rational_of_fixed fun σ => congrArg (fun A => A i j) (hN σ)) hn

end ZilberPink.Coordinates
