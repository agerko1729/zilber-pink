import ZilberPink.ABLGeometric
import ZilberPink.ABLLocus

/-!
# Geometric density in the generic group over the dyadic field

A finite-index group of based loops supplies actual matrices
over the dyadic integers. Under full infinitesimal monodromy
they detect all polynomial relations on the generic group
over any characteristic-zero field.
-/

namespace ZilberPink.Coordinates.Variation

open Set MatrixWords
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) (z : X)

open RationalLocus DyadicOrbit.MatrixRows

def dyadicLoops : V.genericLoops hs z →* Square ℤ_[2] r :=
  (Int.castRingHom ℤ_[2]).mapMatrix.toMonoidHom.comp (V.integralLoops hs z)

theorem dyadicLoops_map (g : V.genericLoops hs z) :
    (V.dyadicLoops hs z g).map (algebraMap ℤ_[2] ℚ_[2]) = (V.integralLoops hs z g).map (Int.castRingHom ℚ_[2]) :=
  Matrix.ext fun i j => map_intCast (algebraMap ℤ_[2] ℚ_[2]) (V.integralLoops hs z g i j)

theorem integralLoops_points (K : Type) [Field K] [CharZero K] (g : V.genericLoops hs z) :
    (V.integralLoops hs z g).map (Int.castRingHom K) ∈ RationalLocus.points K (V.genericGroup z) := by
  apply cast_mem
  · rw [V.integralLoops_cast]
    exact g.property.1.2
  intro he
  have h := g.val.det_left_ne_zero
  rw [← V.integralLoops_cast hs z g] at h
  change ((Int.castRingHom ℂ).mapMatrix (V.integralLoops hs z g)).det ≠ 0 at h
  rw [← RingHom.map_det,he,map_zero] at h
  exact h rfl

theorem dyadicLoops_points (g : V.genericLoops hs z) :
    (V.dyadicLoops hs z g).map (algebraMap ℤ_[2] ℚ_[2]) ∈ RationalLocus.points ℚ_[2] (V.genericGroup z) := by
  rw [V.dyadicLoops_map]
  exact V.integralLoops_points hs z _ g

variable {V hs z} (h : V.FullMonodromyLie hs z) (x : X)

include h in
theorem FullMonodromyLie.integralLoops_equations (K : Type) [Field K] [CharZero K]
    (p : MvPolynomial (Fin r × Fin r) K) :
    (∀ g, MvPolynomial.eval (coordinates ((V.integralLoops hs x g).map (Int.castRingHom K))) p = 0) ↔
      ∀ T ∈ RationalLocus.points K (V.genericGroup x), MvPolynomial.eval (coordinates T) p = 0 :=
  ⟨fun hp _ hT => dense_of_complex K _ _ (h.integralLoops_dense x).ge p hp hT,
    fun hp g => hp _ (V.integralLoops_points hs x K g)⟩

include h in
theorem FullMonodromyLie.denseAtDegree_of_contains {Γ : Type} [Group Γ] (τ : Γ →* Square ℤ_[2] r)
    (he : range (V.dyadicLoops hs x) ⊆ range τ) (d : ℕ) :
    DenseAtDegree τ d (RationalLocus.points ℚ_[2] (V.genericGroup x)) := by
  intro p _ hp T hT
  let F := algebraMap ℤ_[2] ℚ_[2]
  let q := MvPolynomial.map F p
  have ht (g) : MvPolynomial.eval (coordinates ((V.integralLoops hs x g).map (Int.castRingHom ℚ_[2]))) q = 0 := by
    obtain ⟨j,hj⟩ := he (mem_range_self g)
    rw [← V.dyadicLoops_map,← hj]
    change MvPolynomial.eval (F ∘ coordinates (τ j)) (MvPolynomial.map F p) = 0
    rw [MvPolynomial.eval_map,← MvPolynomial.eval₂_comp,hp,map_zero]
  exact (MvPolynomial.eval_map _ _ _).symm.trans ((h.integralLoops_equations x _ q).mp ht T hT)

include h in
theorem FullMonodromyLie.dyadicLoops_dense (d : ℕ) :
    DenseAtDegree (V.dyadicLoops hs x) d (RationalLocus.points ℚ_[2] (V.genericGroup x)) :=
  h.denseAtDegree_of_contains x _ Subset.rfl d

end
end ZilberPink.Coordinates.Variation
