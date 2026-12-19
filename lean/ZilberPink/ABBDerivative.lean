import ZilberPink.ABBTangent
import ZilberPink.Filtered

/-!
# Rank preservation after displacement to the graph

The target coordinates used to express the low differential
rows need only be injective. They may differ between the
two points, as may the maximal systems and the target spaces.
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Filter Coordinates Separation PrimeChart Module

variable {n b : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x y : ℕ → Vec n}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]

private theorem rank_add_kernel {T : Submodule ℂ (Vec n)} {A : Matrix (Fin b) (Fin n) ℂ}
    {D : Vec n →L[ℂ] E} {R : E →L[ℂ] Vec b}
    (h : Function.Injective R ∧ ∀ v ∈ T, R (D v) = A.mulVec v) :
    finrank ℂ (T.map D.toLinearMap) + finrank ℂ ↥(T ⊓ A.mulVecLin.ker) = finrank ℂ T := by
  have he : T ⊓ D.toLinearMap.ker = T ⊓ A.mulVecLin.ker := by
    ext v
    change (v ∈ T ∧ D v = 0) ↔ (v ∈ T ∧ A.mulVec v = 0)
    by_cases hv : v ∈ T
    · rw [← h.2 v hv,map_eq_zero_iff R h.1]
    simp [hv]
  rw [← he]
  exact Filtered.map_add_kernel D.toLinearMap T

variable (N : MaximalSystem L u x) (G : MaximalSystem L u y) {A : ℕ → Matrix (Fin b) (Fin n) (JetRing n)}
    {D : ℕ → Vec n →L[ℂ] E} {D' : ℕ → Vec n →L[ℂ] F} {R : ℕ → E →L[ℂ] Vec b} {R' : ℕ → F →L[ℂ] Vec b}

theorem rank_derivative_of_prime_eq (hu : Tendsto u (L : Filter ℕ) atTop)
    (he : N.prime =ᶠ[(L : Filter ℕ)] G.prime) (hA : LowMatrix L u A)
    (hf : ∀ᶠ a in (L : Filter ℕ), Function.Injective (R a) ∧
      ∀ v ∈ zariskiTangent (N.prime a) (x a), R a (D a v) = (systemAt A x a).mulVec v)
    (hf' : ∀ᶠ a in (L : Filter ℕ), Function.Injective (R' a) ∧
      ∀ v ∈ zariskiTangent (G.prime a) (y a), R' a (D' a v) = (systemAt A y a).mulVec v) :
    ∀ᶠ a in (L : Filter ℕ), finrank ℂ ((zariskiTangent (N.prime a) (x a)).map (D a).toLinearMap) =
      finrank ℂ ((zariskiTangent (G.prime a) (y a)).map (D' a).toLinearMap) := by
  filter_upwards [hf,hf',N.tangent_inf_eq G hu he hA,N.finrank_tangent_eq G hu he] with a hf hf' hi ht
  have h₁ := rank_add_kernel hf
  have h₂ := rank_add_kernel hf'
  omega

theorem rank_derivative_eq {g : ℝ} (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hg : Gap L u g x) (hg' : Gap L u g y)
    (he : ∀ i, Negligible L u g (fun a => x a i - y a i)) (hA : LowMatrix L u A)
    (hf : ∀ᶠ a in (L : Filter ℕ), Function.Injective (R a) ∧
      ∀ v ∈ zariskiTangent (N.prime a) (x a), R a (D a v) = (systemAt A x a).mulVec v)
    (hf' : ∀ᶠ a in (L : Filter ℕ), Function.Injective (R' a) ∧
      ∀ v ∈ zariskiTangent (G.prime a) (y a), R' a (D' a v) = (systemAt A y a).mulVec v) :
    ∀ᶠ a in (L : Filter ℕ), finrank ℂ ((zariskiTangent (N.prime a) (x a)).map (D a).toLinearMap) =
      finrank ℂ ((zariskiTangent (G.prime a) (y a)).map (D' a).toLinearMap) :=
  N.rank_derivative_of_prime_eq G hu.2 (N.eq_of_residue G hu hm hg hg' he) hA hf hf'

end ZilberPink.Precision.Locus.MaximalSystem
