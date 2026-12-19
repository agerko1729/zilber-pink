import ZilberPink.FrickeGenerators
import ZilberPink.FrickeCharacters
import ZilberPink.InertiaTrace
import ZilberPink.WeilResidueArithmetic

/-!
# Arithmetic invariance for every rank-two variation on the thrice punctured sphere
-/

namespace ZilberPink.Coordinates.AffineLine

open Function Set RiemannCover RiemannCover.Inertia Trace ZilberPink.Arithmetic
noncomputable section

local notation "P" => Fricke.points

theorem algebraic_zero_one : ∀ t ∈ P, IsAlgebraic ℚ t := by
  simp [Fricke.points]
  exact ⟨isAlgebraic_zero,isAlgebraic_one⟩

variable {x : Space P} (hx : IsAlgebraic ℚ (planePoint x).val) (V : Variation (model P) 2)

theorem invariant_rank_two (g : RiemannCover.galoisGroup (planePoint x)) :
    dyadicCharacter (V.integerPiMatrices x) ∘ galoisAction algebraic_zero_one hx g =
      dyadicCharacter (V.integerPiMatrices x) := by
  let ρ := V.integerPiMatrices x
  let A := galoisAction algebraic_zero_one hx g
  let e := MulEquiv.ofBijective (planeLoops x) (planeLoops_bijective x)
  let f := (eta _).comp e.symm.toMonoidHom
  let τ := (completedMatrices ρ).comp (A.toMonoidHom.comp f)
  let σ := (completedMatrices ρ).comp f
  have he (u : Loops (planePoint x)) : planeLoops x (e.symm u) = u := e.apply_symm_apply _
  have hp (b : Place) (hb : b.conjugate (extension g).val = b) (u : Loops (planePoint x))
      (hu : Meridian b u) (n : ℕ) : Fricke.tr τ (u^n) = Fricke.tr σ (u^n) := by
    have hd : Meridian b (planeLoops x (e.symm u)) := by rwa [he]
    have hd' : Meridian (b.conjugate (extension g).val) (planeLoops x (e.symm u)) := by rwa [hb]
    change dyadicCharacter ρ (A (eta _ (e.symm (u^n)))) = dyadicCharacter ρ (eta _ (e.symm (u^n)))
    rw [map_pow,dyadicCharacter_eta]
    exact dyadicCharacter_meridian V algebraic_zero_one hx g hd hd' n
  obtain ⟨a,b,ha,hb,hc,hgen⟩ := Fricke.generators (planePoint x)
  have h₁ := hp (some 1) (by simp [Place.conjugate]) a ha
  have h₂ := hp (some 0) (by simp [Place.conjugate]) b hb
  have h₃ := hp none rfl (a*b) hc
  have ht := Fricke.equal_of_five τ σ a b (by simpa only [pow_one] using h₁ 1)
    (by simpa only [pow_one] using h₂ 1) (by simpa only [pow_one] using h₃ 1) (h₁ 2) (h₂ 2) hgen
  apply funext
  refine completed_ext ((dyadicCharacter_continuous ρ).comp (galoisAction_apply_continuous _ hx g))
    (dyadicCharacter_continuous ρ) ?_
  intro t
  obtain ⟨u,rfl⟩ := e.symm.surjective t
  exact ht u

theorem finite_traceOrbit_rank_two :
    (traceOrbit (galoisAction algebraic_zero_one hx) (matrixTrace (V.dyadicPi x))).Finite := by
  rw [Variation.dyadicPi,finite_matrixOrbit_iff]
  refine (finite_singleton (dyadicCharacter (V.integerPiMatrices x))).subset ?_
  rintro _ ⟨g,rfl⟩
  exact invariant_rank_two hx V g⁻¹

theorem hodgeReturns_rank_two : HodgeReturns algebraic_zero_one hx V :=
  (finite_traceOrbit_iff_hodgeReturns _ _ _).mp (finite_traceOrbit_rank_two hx V)

end
end ZilberPink.Coordinates.AffineLine
