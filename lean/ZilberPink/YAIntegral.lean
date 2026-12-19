import ZilberPink.YALevel

/-!
# The ordinary dyadic system from an integral span algebra

The inputs are a word basis starting with the identity and a
nondegenerate integral trace pairing. They give the exact
normalization, Gram and integrality properties in the comparison.
-/

namespace ZilberPink.Trace
open Matrix
noncomputable section

variable {W D T R S : Type*} [Group W] [Fintype D] [DecidableEq D] [Fintype T]
  [CommRing R] [CommRing S]

theorem reduce_gram (f : R →+* S) (X : Pointed W D R) (w : T → W) (b : D → T → R) :
    gram (reduce f X) w (fun i a => f (b i a)) = f.mapMatrix (gram X w b) := by
  ext i j
  change (∑ a, f (b i a) • ((f ∘ X.row) ᵥ* (X.P (w a)).map f)) j =
    f ((∑ a, b i a • (X.row ᵥ* X.P (w a))) j)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, RingHom.map_vecMul]

variable {A : Type*} [Ring A]
  (ρ : W →* A) (B : Module.Basis D ℤ A) (tr : A →ₗ[ℤ] ℤ)

theorem integral_regular {e : D} {w : T → W} {b : D → T → ℤ} (he : B e = 1)
    (hb : ∀ j, ∑ a, b j a • ρ (w a) = B j)
    (htr : ∀ x : A, (∀ y, tr (x*y) = 0) → x = 0) :
    ∃ X : Pointed W D ℤ_[2], Normalized X e w (fun i a => (b i a : ℤ_[2])) ∧
      (gram X w (fun i a => (b i a : ℤ_[2]))).det ≠ 0 ∧
      ∀ a, coefficient X e a = (tr (ρ a) : ℤ_[2]) := by
  let X := regular ρ B tr
  let f := Int.castRingHom ℤ_[2]
  refine ⟨reduce f X, reduce_normalized f (regular_normalized ρ B tr he hb), ?_, ?_⟩
  · change (gram (reduce f X) w (fun i a => f (b i a))).det ≠ 0
    rw [reduce_gram, ← RingHom.map_det]
    exact Int.cast_ne_zero.mpr (regular_det_ne_zero ρ B tr hb htr)
  · intro a
    calc
      _ = f (coefficient X e a) := (f.map_vecMul _ _ _).symm
      _ = _ := congrArg f (regular_coefficient ρ B tr he a)

end
end ZilberPink.Trace
