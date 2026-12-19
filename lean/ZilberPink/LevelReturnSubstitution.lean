import ZilberPink.LevelReturnConstants

/-!
# Substitution in locally closed sets over embedded fields
-/

namespace ZilberPink.SheetReturns.ArithmeticPiece

open Set Function MvPolynomial Separation
noncomputable section

variable {d : ℕ} {S : Set (Coordinates.Vec d)} {E : CoeffField}

theorem substitute (h : ArithmeticPiece E S) {K : Type} [Field K]
    (f : E →+* K) (b c : K →+* ℂ) (hb : b.comp f = algebraMap E ℂ) (hc : c.comp f = algebraMap E ℂ)
    (x : Fin d → K) (hx : b ∘ x ∈ S) : c ∘ x ∈ S := by
  obtain ⟨I,U,rfl⟩ := h
  have he (p : MvPolynomial (Fin d) E) : eval₂ (algebraMap E ℂ) (c ∘ x) p = 0 ↔
      eval₂ (algebraMap E ℂ) (b ∘ x) p = 0 := by
    have eqn (a : K →+* ℂ) (ha : a.comp f = algebraMap E ℂ) :
        eval₂ (algebraMap E ℂ) (a ∘ x) p = a (eval₂ f x p) := by rw [eval₂_comp_left,ha]
    rw [eqn b hb,eqn c hc,map_eq_zero_iff c c.injective,map_eq_zero_iff b b.injective]
  obtain ⟨hx,p,hp,hn⟩ := hx
  exact ⟨fun _ h => (he _).mpr (hx _ h),p,hp,mt (he _).mp hn⟩

theorem sends (h : ArithmeticPiece E S) (σ : ℂ ≃+* ℂ) (hs : ∀ v ∈ E, σ v = v) {x : Coordinates.Vec d}
    (hx : x ∈ S) : σ ∘ x ∈ S :=
  h.substitute (algebraMap E ℂ) (RingHom.id ℂ) σ.toRingHom rfl (RingHom.ext fun v => hs _ v.property) x hx

end
end ZilberPink.SheetReturns.ArithmeticPiece
