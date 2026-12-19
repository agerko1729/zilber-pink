import ZilberPink.InertiaProfinite
import ZilberPink.InertiaFermat
import ZilberPink.WeilResidueLineTest

/-!
# Peripheral characters of integral variations after arithmetic substitution
-/

namespace ZilberPink.Coordinates.AffineLine

open Function RiemannCover RiemannCover.Inertia Energy.Hermitian Trace
noncomputable section

variable {P : Finset ℂ} {x : Space P} {r : ℕ} (V : Variation (model P) r)
    {b : Place} {a d : (model P).Loops x}

theorem growth_of_meridian (h : Meridian b (planeLoops x a)) :
    PolynomialGrowth ((V.integerPiMatrices x a).map (Int.castRingHom ℂ)) := by
  have he : (V.integerPiMatrices x a).map (Int.castRingHom ℂ) =
      V.loopMatrices (classicalLine P) (planePoint x) (planeLoops x a) :=
    (V.integerPiMatrices_cast x a).trans (planeLoops_matrix x V a).symm
  rw [he]
  cases b with
  | some p =>
    obtain ⟨R,u,hu,hR,hU,ha⟩ := h
    exact finiteEnd_power_bound V (planePoint x) hU hu hR ha
  | none =>
    obtain ⟨R,u,hu,hR,hU,ha⟩ := h
    exact infinityEnd_power_bound V (planePoint x) hU hu hR ha

private theorem matrix_trace_conj {G : Type} [Group G] {R : Type} [CommRing R]
    (ρ : G →* Matrix (Fin r) (Fin r) R) (u v : G) (n : ℕ) :
    (ρ ((v*u*v⁻¹)^n)).trace = (ρ (u^n)).trace := by
  have eq : (v*u*v⁻¹)^n = v*(u^n)*v⁻¹ := (map_pow (MulAut.conj v) u n).symm
  rw [eq,map_mul,Matrix.trace_mul_comm,← map_mul,inv_mul_cancel_left]

theorem dyadicCharacter_meridian (hP : ∀ t ∈ P, IsAlgebraic ℚ t)
    (hx : IsAlgebraic ℚ (planePoint x).val) (g : RiemannCover.galoisGroup (planePoint x))
    (ha : Meridian b (planeLoops x a))
    (hd : Meridian (b.conjugate (extension g).val) (planeLoops x d)) (n : ℕ) :
    dyadicCharacter (V.integerPiMatrices x) (galoisAction hP hx g (eta _ (a^n))) =
      ((V.integerPiMatrices x (d^n)).trace : ℤ_[2]) := by
  let ρ := V.integerPiMatrices x
  let H := (completedMatrices ρ).comp (planeEquiv x).symm.toMonoidHom
  let f := fun t => (H (t^n)).trace
  have hc : Continuous f :=
    ((dyadicCharacter_continuous ρ).comp (planeEquiv_symm_continuous x)).comp (continuous_id.pow n)
  have he (u : (model P).Loops x) : planeEquiv x (eta _ u) = eta _ (planeLoops x u) :=
    completedMap_eta _ _
  have hf (u : (model P).Loops x) : f (eta _ (planeLoops x u)) = ((ρ (u^n)).trace : ℤ_[2]) := by
    change dyadicCharacter ρ ((planeEquiv x).symm (eta _ (planeLoops x u) ^ n)) = _
    rw [← he,← map_pow,MulEquiv.symm_apply_apply,← map_pow,dyadicCharacter_eta]
  have hp (k : ℕ) (hk : k.Coprime (modulus r)) :
      f (eta _ (planeLoops x d)^k) = f (eta _ (planeLoops x d)) := by
    have ht := growth_pow (growth_of_meridian V hd) n
    rw [← Matrix.map_pow] at ht
    rw [← map_pow,← map_pow,hf,hf,← pow_mul,mul_comm k n,pow_mul,map_pow,map_pow,trace_pow ht k hk]
  have hh := class_function_eq (extension g) ha hd hc (fun u v => matrix_trace_conj H u v n)
    (by have := modulus_pos r; omega) hp
  rw [hf,← he] at hh
  change f (RiemannCover.galoisAction hP hx g (planeEquiv x (eta _ a))) = _ at hh
  rw [← galoisAction_plane] at hh
  change dyadicCharacter ρ ((planeEquiv x).symm ((planeEquiv x (galoisAction hP hx g (eta _ a))) ^ n)) = _ at hh
  rwa [← map_pow,MulEquiv.symm_apply_apply,← map_pow,← map_pow] at hh

end
end ZilberPink.Coordinates.AffineLine
