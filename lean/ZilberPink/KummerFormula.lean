import ZilberPink.KummerAbove

/-!
# Gaussian rational functions on a polynomial cover
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

theorem fixes_gaussian (σ : ℂ ≃+* ℂ) (hσ : σ Complex.I = Complex.I) :
    σ.toRingHom.comp (algebraMap Gaussian.field ℂ) = algebraMap Gaussian.field ℂ := by
  let φ := (σ.toRingHom.comp (algebraMap Gaussian.field ℂ)).toRatAlgHom
  let ψ := (algebraMap Gaussian.field ℂ).toRatAlgHom
  have h : φ = ψ := by
    apply IntermediateField.adjoin_algHom_ext
    intro x hx
    change σ x = x
    rwa [Set.mem_singleton_iff.mp hx]
  exact congrArg AlgHom.toRingHom h

theorem rational_equivariant {n : ℕ} (P Q : Fin n → Polynomial Gaussian.field) :
    Equivariant (fun x i => (P i).eval₂ (algebraMap Gaussian.field ℂ) x /
      (Q i).eval₂ (algebraMap Gaussian.field ℂ) x) := by
  intro σ hσ x i
  have h (p : Polynomial Gaussian.field) : σ (p.eval₂ (algebraMap Gaussian.field ℂ) x) =
      p.eval₂ (algebraMap Gaussian.field ℂ) (σ x) := by
    change σ.toRingHom _ = _
    rw [← eval_map,← eval₂_at_apply,← eval_map,Polynomial.map_map,fixes_gaussian σ hσ,eval_map]
    rfl
  simp only [map_div₀,h]

theorem Equivariant.comp_poly {n : ℕ} {g : ℂ → Coordinates.Vec n} (hg : Equivariant g)
    (p : Polynomial ℤ) : Equivariant (fun x => g ((poly p).eval x)) := by
  intro σ hσ x i
  have he : (poly p).map σ.toRingHom = poly p := by
    unfold poly
    rw [Polynomial.map_map,Subsingleton.elim (σ.toRingHom.comp (Int.castRingHom ℂ)) (Int.castRingHom ℂ)]
  have h : σ ((poly p).eval x) = (poly p).eval (σ x) := by
    change σ.toRingHom _ = _
    rw [← eval₂_at_apply,← eval_map,he]
    rfl
  simpa only [h] using hg σ hσ ((poly p).eval x) i

theorem FullPackets.of_formula {n : ℕ} {z x : ℂ} {v : Coordinates.Vec n} {H K : ℝ}
    (h : FullPackets v z H K) {p : Polynomial ℤ} (hp : ramified p) (hx : (poly p).eval x = z)
    {g : ℂ → Coordinates.Vec n} (hg : Equivariant g) (he : g z = v) :
    ∃ (E : Separation.CoeffField) (_ : NumberField E), Complex.I ∈ E ∧ z ∈ E ∧ x ∈ E ∧ (∀ i, v i ∈ E) ∧
      ∀ (F : Separation.CoeffField) [NumberField F], E ≤ F → ∀ y, (poly p).eval y = z →
        0 < mass (fullPacket F v z x y) ∧ H ≤ p.natDegree * K * mass (fullPacket F v z x y) := by
  obtain ⟨E,hE,hi,hz,hx,hv,hh⟩ := h p _ hp (hg.comp_poly p) x hx ((congrArg g hx).trans he)
  exact ⟨E,hE,hi,hz,hx,hv,fun F hF h y hy => hh F h y hy ((congrArg g hy).trans he)⟩

end
end ZilberPink.Precision.LineApprox
