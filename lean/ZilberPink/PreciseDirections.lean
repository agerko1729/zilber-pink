import ZilberPink.DomainBound
import ZilberPink.OrbitRank
import ZilberPink.PeriodRank
import ZilberPink.ResidueCorrection
import ZilberPink.ResidueMatrix

/-!
# Independent projected directions after correction

An eventual full rank minor with moderate inverse gives exact
kernel vectors differing negligibly from the approximate columns.
A moderate projection and a moderate left inverse on the original
projected columns ensure independence after correction. We apply
this to the filtration-lowering entries of the moving marking.
-/

namespace ZilberPink

open Filter Precision

variable {l : Filter ℕ} {u : ℕ → ℕ} {g : ℝ}

namespace MinorCorrection

variable {I J S T : Type*} [Fintype J] [Fintype S] [Fintype T] [DecidableEq T] {b : ℕ}
  {A : ℕ → Matrix I J ℂ} {B : ℕ → Matrix J T ℂ} {P : ℕ → Matrix S J ℂ}
  {L : ℕ → Matrix T S ℂ} {row : ℕ → Fin b → I} {col : ℕ → Fin b → J}

/-- Correct all columns at once, preserving independence of their
projections eventually. No bound on the size of the columns is needed. -/
theorem exists_exact_columns (hu : 0 ≤ g ∧ Tendsto u l atTop)
    (hfull : ∀ᶠ n in l, (A n).rank = b ∧ ((A n).submatrix (row n) (col n)).det ≠ 0)
    (hres : ∀ i j, Negligible l u g (fun n => (A n * B n) (row n i) j))
    (hinv : ∀ i j, Moderate l u g (fun n => ((A n).submatrix (row n) (col n))⁻¹ i j))
    (hP : ∀ i j, Moderate l u g (fun n => P n i j))
    (hL : ∀ i j, Moderate l u g (fun n => L n i j)) (hleft : ∀ᶠ n in l, L n * (P n * B n) = 1) :
    ∃ W : ℕ → Matrix J T ℂ, (∀ n, A n * W n = 0) ∧
      (∀ i j, Negligible l u g (fun n => W n i j - B n i j)) ∧
      ∀ᶠ n in l, LinearIndependent ℂ (P n * W n).col := by
  choose w hw he using fun j : T =>
    exists_exact_approximation (v := fun n => (B n).col j) hu hfull (fun i => hres i j) hinv
  let W : ℕ → Matrix J T ℂ := fun n i j => w j n i
  have hd (i : J) (j : T) : Negligible l u g (fun n => W n i j - B n i j) := by
    simpa only [W, Matrix.col_apply, neg_sub] using (he j i).neg
  refine ⟨W, ?_, hd, eventually_linearIndependent hu hL hleft ?_⟩
  · intro n
    ext i j
    exact congrFun (hw j n) i
  · intro i j
    simpa only [Matrix.mul_sub, Matrix.sub_apply] using
      negligible_matMul_right hu (B := fun n => W n - B n) hP hd i j

end MinorCorrection

namespace Coordinates

variable {r s t k b : ℕ}

/-- Matrix of the linear map detecting failure of the moving
marking's derivative to preserve the flag. -/
noncomputable def directionMatrix (a : Fin r → ℤ) (H : Mat r) (Ψ : Vec t → Mat r) :
    Matrix (lowerEntries a) (Fin t) ℂ :=
  LinearMap.toMatrix' ((lowerCoordinates a H).comp (tangentMap Ψ))

theorem directionMatrix_kernel (a : Fin r → ℤ) (H : Mat r) (Ψ : Vec t → Mat r)
    (hH : H.det ≠ 0) (v : Vec t) :
    (directionMatrix a H Ψ).mulVec v = 0 ↔ tangent Ψ v ∈ parabolicSpace a H := by
  rw [directionMatrix, LinearMap.toMatrix'_mulVec]
  exact lowerCoordinates_eq_zero_iff a H (tangent Ψ v) (isUnit_iff_ne_zero.mpr hH)

/-- Matrix of the source differential at the center. -/
noncomputable def projectionMatrix (p : Vec t → Vec s) : Matrix (Fin s) (Fin t) ℂ :=
  LinearMap.toMatrix' (fderiv ℂ p 0).toLinearMap

/-- The directions field of a comparison germ follows eventually
from these finite-precision bounds on its marking and projection.
The size of the required independent family is fixed along the sequence. -/
theorem eventually_directions (hu : 0 ≤ g ∧ Tendsto u l atTop)
    (a : Fin r → ℤ) (H : ℕ → Mat r) (Ψ : ℕ → Vec t → Mat r) (p : ℕ → Vec t → Vec s)
    (hH : ∀ᶠ n in l, (H n).det ≠ 0)
    (B : ℕ → Matrix (Fin t) (Fin k) ℂ) (L : ℕ → Matrix (Fin k) (Fin s) ℂ)
    (row : ℕ → Fin b → lowerEntries a) (col : ℕ → Fin b → Fin t) :
    let A := fun n => directionMatrix a (H n) (Ψ n)
    let P := fun n => projectionMatrix (p n)
    let C := fun n => (A n).submatrix (row n) (col n)
    (∀ᶠ n in l, (A n).rank = b ∧ (C n).det ≠ 0) →
    (∀ i j, Negligible l u g (fun n => (A n * B n) (row n i) j)) →
    (∀ i j, Moderate l u g (fun n => C n i j)) →
    Moderate l u g (fun n => (C n).det⁻¹) →
    (∀ i j, Moderate l u g (fun n => P n i j)) →
    (∀ i j, Moderate l u g (fun n => L n i j)) →
    (∀ᶠ n in l, L n * (P n * B n) = 1) →
    ∀ᶠ n in l, ∃ c : Fin k → Vec t, LinearIndependent ℂ (fun i => fderiv ℂ (p n) 0 (c i)) ∧
      ∀ i, tangent (Ψ n) (c i) ∈ parabolicSpace a (H n) := by
  intro A P C hfull hres hC hdet hP hL hleft
  obtain ⟨W, hw, _, hi⟩ := MinorCorrection.exists_exact_columns
    (A := A) (row := row) (col := col) hu hfull hres (moderate_inv hu hC hdet) hP hL hleft
  filter_upwards [hi, hH] with n hn hb
  refine ⟨(W n).col, ?_, ?_⟩
  · have he : (P n * W n).col = fun i => fderiv ℂ (p n) 0 ((W n).col i) := by
      funext i
      exact LinearMap.toMatrix'_mulVec (fderiv ℂ (p n) 0).toLinearMap ((W n).col i)
    rwa [he] at hn
  · intro i
    apply (directionMatrix_kernel a (H n) (Ψ n) hb _).mp
    exact congrArg (fun E : Matrix (lowerEntries a) (Fin k) ℂ => E.col i) (hw n)

end Coordinates
end ZilberPink
