import ZilberPink.ACCRowDefs
import ZilberPink.ABLLocus

/-!
# Agreement of integral relations from polynomial density

The complex closure and the dyadic locus must be
related. A common family of integral matrices dense
on the complex side is one sufficient condition.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace MatrixRows

open MvPolynomial

variable {Γ : Type} [Group Γ] {r d : ℕ}

open Coordinates RationalLocus

local notation "K" => ℚ_[2]

private theorem eval_cast {T : Type} [CommRing T] (B : Square ℤ r) (p : MvPolynomial (Fin r × Fin r) ℤ) :
    eval₂ (Int.castRingHom T) (coordinates (B.map (Int.castRingHom T))) p = (eval (coordinates B) p : ℤ) :=
  (eval₂_comp _ _ _).symm

private theorem eval_cast_map {T S : Type} [CommRing T] [CommRing S] (f : T →+* S) (B : Square S r)
    (p : MvPolynomial (Fin r × Fin r) ℤ) :
    eval₂ f (coordinates B) (MvPolynomial.map (Int.castRingHom T) p) =
      eval₂ (Int.castRingHom S) (coordinates B) p := by
  rw [eval₂_map,show f.comp (Int.castRingHom T) = Int.castRingHom S from Subsingleton.elim _ _]

variable {τ : Γ →* Square R r} {G : Set (Mat r)}

theorem integral_equations_of_containment (hτ : ∀ g, (τ g).map (algebraMap R K) ∈ points K G)
    (p : MvPolynomial (Fin r × Fin r) ℤ) (hp : ∀ T ∈ G, eval₂ (Int.castRingHom ℂ) (coordinates T) p = 0) :
    ∀ g, eval₂ (Int.castRingHom R) (coordinates (τ g)) p = 0 := by
  intro g
  let F := algebraMap R K
  have he := (hτ g).2 (MvPolynomial.map (Int.castRingHom ℚ) p) (fun T hT => by rw [eval_cast_map]; exact hp T hT)
  rw [eval_cast_map] at he
  apply (map_eq_zero_iff _ (IsFractionRing.injective R K)).mp
  rw [eval₂_comp_left,show F.comp (Int.castRingHom R) = Int.castRingHom K from Subsingleton.elim _ _]
  exact he

theorem equationsAgree_of_dense {J : Type} (T : J → Square ℤ r)
    (hτ : ∀ g, (τ g).map (algebraMap R K) ∈ points K G) (hd : DenseAtDegree τ d (points K G))
    (hT : ∀ j, (T j).map (Int.castRingHom K) ∈ points K G)
    (hc : G ⊆ frameClosure (Set.range (fun j => (T j).map (Int.castRingHom ℂ)))) : EquationsAgree τ d G := by
  intro p
  refine ⟨?_,integral_equations_of_containment hτ p.val⟩
  intro hp B hB
  let v := (Poly.decode ℤ r d).symm p
  let q := Poly.decode R r d (ShortRows.column v)
  have he : MvPolynomial.map (Int.castRingHom R) p.val = q.val := by
    rw [← (Poly.decode ℤ r d).apply_symm_apply p,Poly.map_decode]
    rfl
  have hq (g) : eval (coordinates (τ g)) q.val = 0 := by
    rw [← he,eval_map,hp]
  rw [← eval_map]
  apply (hc hB).2
  rintro _ ⟨j,rfl⟩
  have hj := hd q.val ((mem_restrictTotalDegree _ _ _).mp q.property) hq _ (hT j)
  rw [← he,eval_cast_map,eval_cast,Int.cast_eq_zero] at hj
  change eval (coordinates ((T j).map (Int.castRingHom ℂ))) _ = 0
  rw [eval_map,eval_cast,hj,Int.cast_zero]

end MatrixRows

end
end ZilberPink.DyadicOrbit
