import ZilberPink.SpreadExtension
import ZilberPink.DetectorPairing
import ZilberPink.IntegralRepresentation

/-!
# Polarization and lattice of a moving extension

Polynomial closure preserves every invariant rational
bilinear form. Finite trace orbit supplies an extension
in this closure and a single integral marking.
-/

namespace ZilberPink

open Set Arithmetic

noncomputable section

theorem Arithmetic.InClosure.isometry {K : Type} [Field K] {r : ℕ} {S : Set (Square K r)} {A : Square K r}
    (h : InClosure K S A) (Q : Square K r) (hi : ∀ T ∈ S, T.transpose * Q * T = Q) :
    A.transpose * Q * A = Q := by
  let X : Square (MvPolynomial (Fin (r*r)) K) r := fun i j => MvPolynomial.X (finProdFinEquiv (i,j))
  let D := Q.map (MvPolynomial.C : K →+* MvPolynomial (Fin (r*r)) K)
  let P := X.transpose * D * X
  have he (T : Square K r) : P.map (MvPolynomial.eval (entries T)) = T.transpose * Q * T := by
    have hx : X.map (MvPolynomial.eval (entries T)) = T := by
      ext i j
      exact (MvPolynomial.eval_X _).trans (entries_pair T i j)
    have hd : D.map (MvPolynomial.eval (entries T)) = Q := by
      ext i j
      exact MvPolynomial.eval_C _
    simp only [P,Matrix.map_mul,Matrix.transpose_map,hx,hd]
  ext i j
  have he' (T : Square K r) :
      MvPolynomial.eval (entries T) (P i j - MvPolynomial.C (Q i j)) = (T.transpose * Q * T) i j - Q i j := by
    rw [map_sub,MvPolynomial.eval_C,← he]
    rfl
  apply sub_eq_zero.mp
  rw [← he']
  exact inClosure_iff_entries.mp h _ fun T hT => by rw [he',hi T hT,sub_self]

namespace Coordinates.FaithfulSpread

variable {A : ModelObj} {z : A.X} (D : FaithfulSpread A z) {r : ℕ} (V : Variation A.M r)

theorem rational_loop (u : A.M.Loops z) :
    (D.rational V (D.splitExact.kernelEquiv u)).map (algebraMap ℚ ℂ) = V.piMatrices (A.M.point z) u := by
  change ((V.integerPiMatrices z (D.splitExact.kernelEquiv.symm (D.splitExact.kernelEquiv u))).map
    (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) = _
  rw [MulEquiv.symm_apply_apply,← V.integerPiMatrices_cast]
  ext i j
  exact map_intCast (algebraMap ℚ ℂ) _

theorem isometry_of_closure {T : Square ℚ r} (h : InClosure ℚ (range (D.rational V)) T) :
    ∀ v u, pairing (V.Q z) ((T.map (algebraMap ℚ ℂ)).mulVec v) ((T.map (algebraMap ℚ ℂ)).mulVec u) =
      pairing (V.Q z) v u := by
  have hi : T.transpose * V.Q z * T = V.Q z := by
    apply h.isometry
    rintro _ ⟨g,rfl⟩
    obtain ⟨a,rfl⟩ := D.splitExact.kernelEquiv.surjective g
    apply Matrix.map_injective (f := algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
    dsimp only
    rw [Matrix.map_mul,Matrix.map_mul,Matrix.transpose_map,D.rational_loop]
    apply (pairing_isometry_iff _ _ _).mp
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = a at hγ
    subst a
    exact V.transportChange_isometry γ
  apply (pairing_isometry_iff _ _ _).mpr
  rw [← Matrix.transpose_map,← Matrix.map_mul,← Matrix.map_mul,hi]

variable {V} (E : V.MonodromySplit A.smooth z)

structure MovingLift where
  H : Subgroup D.total
  contains : D.geometric ≤ H
  finite : H.FiniteIndex
  extension : E.AdjointExtension (insideRep (D.rational E.moving.variation) H)
  unique : ∀ K : E.AdjointExtension (insideRep (D.rational E.moving.variation) H), K = extension
  geometric : ∀ g, InClosure ℚ (range (D.rational E.moving.variation)) (extension.matrixAction g)
  marking : IntegralRepresentation extension.matrixAction

theorem finite_iff_movingLift : D.FiniteTraceOrbit E.moving.variation ↔ Nonempty (D.MovingLift E) := by
  constructor
  · intro h
    obtain ⟨H,hn,hf,L,hu,hg,P,hp,hs,hi⟩ := (D.finite_iff_rational_extension E).mp h
    obtain ⟨R⟩ := exists_integralRepresentation L.matrixAction P hp hs
      (fun g x hx => by rw [L.matrixAction_mulVec]; exact hi g x hx)
    exact ⟨⟨H,hn,hf,L,hu,hg,R⟩⟩
  rintro ⟨P⟩
  exact (D.finite_iff_rational _).mpr (traceOrbit_finite_of_le P.finite
    (insideRep_stable _ P.H P.contains P.extension.action P.extension.restricts))

end Coordinates.FaithfulSpread
end
end ZilberPink
