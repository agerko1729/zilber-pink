import ZilberPink.ACGDetector

/-!
# Vanishing of integral equations on a bounded-degree hull
-/

namespace ZilberPink.Coordinates.Tensor

open DyadicOrbit.MatrixRows MvPolynomial

variable {r d : ℕ} {G : Set (Mat r)}

theorem integral_vanishing_of_hull {T : Mat r} (hT : act d T ∈ hull d G) (p : Poly ℤ r d)
    (hp : ∀ S ∈ G, eval₂ (Int.castRingHom ℂ) (coordinates S) p.val = 0) :
    eval₂ (Int.castRingHom ℂ) (coordinates T) p.val = 0 := by
  let q := MvPolynomial.map (Int.castRingHom ℚ) p.val
  have hq : q.totalDegree ≤ d := by
    obtain ⟨x,hx⟩ := (Poly.decode ℤ r d).surjective p
    unfold q
    rw [← hx,Poly.map_decode]
    exact (mem_restrictTotalDegree _ _ _).mp (Poly.decode ℚ r d _).property
  obtain ⟨L,hL⟩ := linear_eval_of_degree q d hq
  have he (A : Mat r) : L (act d A) = eval₂ (Int.castRingHom ℂ) (coordinates A) p.val := by
    unfold q at hL
    rw [hL,eval₂_map,show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ from Subsingleton.elim _ _]
    rfl
  have hk : hull d G ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨S,hS,rfl⟩
    exact (he S).trans (hp S hS)
  rw [← he]
  exact hk hT

end ZilberPink.Coordinates.Tensor
