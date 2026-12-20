import ZilberPink.GaugeLineData

/-!
# Finite coefficient spaces for regular matrices on a punctured line
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FilteredLine

abbrev Idx (I : Type) (r n : ℕ) := I × Fin r × Fin r × Fin n

variable {I : Type} {r n : ℕ} (P : Finset ℂ) (e : I → ℕ) (x : Idx I r n → ℂ)

def family (i : I) (z : ℂ) : Mat r :=
  fun j k => (∑ l : Fin n, x (i,j,k,l) * z ^ l.val) / poles P z ^ e i

theorem family_regular (i : I) : Regular P (family P e x i) := by
  refine ⟨e i,fun j k => ∑ l : Fin n, Polynomial.C (x (i,j,k,l)) * Polynomial.X ^ l.val,
    fun z _ j k => ?_⟩
  change _ = Polynomial.evalRingHom z (∑ l : Fin n, _) / _
  rw [map_sum]
  simp [family]

theorem exists_family [Finite I] (U : I → ℂ → Mat r) (hu : ∀ i, Regular P (U i)) :
    ∃ (e : I → ℕ) (n : ℕ) (x : Idx I r n → ℂ), ∀ i z, z ∉ P → U i z = family P e x i z := by
  choose e q hq using hu
  let deg (s : I × Fin r × Fin r) := (q s.1 s.2.1 s.2.2).natDegree
  obtain ⟨N,hN⟩ := Finite.bddAbove_range deg
  refine ⟨e,N+1,fun s => (q s.1 s.2.1 s.2.2.1).coeff s.2.2.2.val,fun i z hz => ?_⟩
  ext j k
  have ht : (q i j k).natDegree < N + 1 := Nat.lt_succ_of_le (hN (mem_range_self (i,j,k)))
  rw [hq i z hz,Polynomial.eval_eq_sum_range' ht,← Fin.sum_univ_eq_sum_range]
  rfl

variable (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
include hp

theorem conjugate_family (σ : ArithmeticAut) (i : I) :
    conjugate σ (family P e x i) = family P e (σ ∘ x) i := by
  funext z
  obtain ⟨w,rfl⟩ := σ.surjective z
  rw [conjugate_apply]
  ext j k
  change σ (family P e x i w j k) = _
  simp only [family,map_div₀,map_pow,map_sum,map_mul,arithmetic_poles hp,comp_apply]

theorem arithmetic_family (hx : ∀ i, IsAlgebraic ℚ (x i)) (i : I) :
    ArithmeticRegular P (family P e x i) := by
  refine (family_regular P e x i).arithmetic hp fun σ z _ => ?_
  rw [← conjugate_apply,conjugate_family P e x hp,show σ ∘ x = x from funext fun t => σ.fix (hx t)]

end FilteredLine
end
end ZilberPink.Fuchsian
