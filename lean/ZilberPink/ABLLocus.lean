import ZilberPink.ABLPolynomials
import ZilberPink.ABGDensity
import ZilberPink.FrameClosure
import ZilberPink.TorusCircle

/-!
# Polynomial density after changing the coefficient field

The locus in GL over a characteristic-zero field is cut
out by all rational polynomials vanishing on the given
complex set. An integral family dense there remains
polynomially dense with arbitrary coefficients in the
new field.
-/

namespace ZilberPink.RationalLocus

open Set Coordinates MvPolynomial DyadicOrbit.MatrixRows
noncomputable section

variable {r : ℕ} (K : Type) [Field K] [CharZero K] (G : Set (Mat r))

abbrev Square (K : Type) (r : ℕ) := Matrix (Fin r) (Fin r) K

def points : Set (Square K r) :=
  {T | T.det ≠ 0 ∧ ∀ q : MvPolynomial (Fin r × Fin r) ℚ,
    (∀ B ∈ G, eval₂ (algebraMap ℚ ℂ) (coordinates B) q = 0) → eval₂ (algebraMap ℚ K) (coordinates T) q = 0}

theorem complex_points (hG : RationalGroup G) : points ℂ G = G := by
  obtain ⟨E,he⟩ := hG.equations
  apply Set.Subset.antisymm
  · intro x hx
    rw [he]
    exact ⟨hx.1,fun q hq => hx.2 q fun _ h => (he ▸ h).2 q hq⟩
  exact fun _ h => ⟨hG.det_ne h,fun _ he => he _ h⟩

private theorem cast_coordinates (T : Square ℤ r) :
    coordinates (T.map (Int.castRingHom K)) = algebraMap ℚ K ∘ coordinates (T.map (Int.castRingHom ℚ)) :=
  funext fun _ => (map_intCast (algebraMap ℚ K) _).symm

theorem cast_mem {T : Square ℤ r} (hT : T.map (Int.castRingHom ℂ) ∈ G) (hne : T.det ≠ 0) :
    T.map (Int.castRingHom K) ∈ points K G := by
  constructor
  · change ((Int.castRingHom K).mapMatrix T).det ≠ 0
    rw [← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hne
  intro q hq
  have he := hq _ hT
  rw [cast_coordinates,← eval₂_comp] at he ⊢
  rw [(map_eq_zero_iff _ (algebraMap ℚ ℂ).injective).mp he,map_zero]

/-- This density uses polynomial vanishing, with arbitrary
coefficients in the target field. -/
theorem dense_of_complex {J : Type} (T : J → Square ℤ r)
    (hG : G ⊆ frameClosure (Set.range (fun j => (T j).map (Int.castRingHom ℂ))))
    (p : MvPolynomial (Fin r × Fin r) K) (hp : ∀ j, eval (coordinates ((T j).map (Int.castRingHom K))) p = 0)
    {B : Square K r} (hB : B ∈ points K G) : eval (coordinates B) p = 0 := by
  let t := fun j => coordinates ((T j).map (Int.castRingHom ℚ))
  apply extension t _ (p := p)
  · intro q hq
    apply hB.2 q
    intro B h
    rw [← eval_map]
    apply (hG h).2
    rintro _ ⟨j,rfl⟩
    change eval (coordinates ((T j).map (Int.castRingHom ℂ))) (map (algebraMap ℚ ℂ) q) = 0
    rw [eval_map,cast_coordinates,← eval₂_comp,show eval _ q = 0 from hq j,map_zero]
  · exact fun j => cast_coordinates K (T j) ▸ hp j

end
end ZilberPink.RationalLocus
