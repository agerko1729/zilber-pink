import ZilberPink.LieDescentComparison

/-!
# Composition and conjugation of regular changes of frame
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {F G : ℂ → Mat r}

theorem Regular.constant (P : Finset ℂ) (M : Mat r) : Regular P (fun _ => M) :=
  ⟨0,fun i j => Polynomial.C (M i j),by simp⟩

theorem Regular.product (hF : Regular P F) (hG : Regular P G) : Regular P (fun z => F z * G z) := by
  obtain ⟨n,a,ha⟩ := hF
  obtain ⟨m,b,hb⟩ := hG
  refine ⟨n+m,a*b,fun z hz i j => ?_⟩
  change (∑ k, F z i k * G z k j) = Polynomial.evalRingHom z (∑ k, a i k * b k j) / _
  rw [map_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ha z hz,hb z hz,div_mul_div_comm,pow_add,map_mul]
  rfl

theorem Regular.conjugated (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (hF : Regular P F) (σ : ArithmeticAut) :
    Regular P (conjugate σ F) := by
  obtain ⟨n,p,h⟩ := hF
  refine ⟨n,fun i j => (p i j).map σ.toRingHom,fun z hz i j => ?_⟩
  obtain ⟨u,rfl⟩ := σ.surjective z
  have hu : u ∉ P := by simpa using off_arithmetic hp σ.symm hz
  rw [conjugate_apply]
  change σ (F u i j) = _
  rw [h u hu,map_div₀,map_pow,arithmetic_poles hp]
  exact congrArg (· / _) (Polynomial.eval_map_apply (p := p i j) σ.toRingHom u).symm
end
end ZilberPink.Fuchsian
