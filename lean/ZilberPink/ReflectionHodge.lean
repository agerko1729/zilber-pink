import ZilberPink.ReflectionCompact
import ZilberPink.ReflectionMeridian

/-!
# Exact arithmetic invariance with one rank-at-most-one local deviation
-/

namespace ZilberPink.Coordinates.AffineLine

open Set Function Trace RiemannCover RiemannCover.Inertia ZilberPink.Arithmetic
noncomputable section

local notation "P" => Fricke.points

variable {x : Space P} {r : ℕ} (hx : IsAlgebraic ℚ (planePoint x).val)
    (V : Variation (model Fricke.points) r) (h : HasReflection V x)

private theorem fixed_places {b : Place} (hb : b ∈ puncturePlaces P) (σ : ℂ ≃+* ℂ) :
    b.conjugate σ = b := by
  have he : b = none ∨ b = some 0 ∨ b = some 1 := by
    simpa [puncturePlaces,Fricke.points] using hb
  rcases he with rfl | rfl | rfl <;> simp [Place.conjugate]

include h in
theorem invariant_of_reflection (g : RiemannCover.galoisGroup (planePoint x)) :
    matrixTrace (V.dyadicPi x) ∘ galoisAction algebraic_zero_one hx g = matrixTrace (V.dyadicPi x) := by
  let ρ := V.dyadicPi x
  let α := galoisAction algebraic_zero_one hx
  let τ := ρ.comp (α g).toMonoidHom
  have hρ : Continuous ρ := dyadic_continuous _
  have hτ : Continuous τ := hρ.comp (galoisAction_apply_continuous _ hx g)
  let e := MulEquiv.ofBijective (planeLoops x) (planeLoops_bijective x)
  let f := (eta _).comp e.symm.toMonoidHom
  have he (u : Loops (planePoint x)) : planeLoops x (e.symm u) = u := e.apply_symm_apply _
  have hp (b : Place) (hb : b ∈ puncturePlaces P) (u : Loops (planePoint x)) (hu : Meridian b u) :
      Reflection.Same τ ρ (f u) := by
    intro n
    have hd : Meridian b (planeLoops x (e.symm u)) := by rwa [he]
    have hd' : Meridian (b.conjugate (extension g).val) (planeLoops x (e.symm u)) := by
      rwa [fixed_places hb]
    change (dyadic _ (α g (eta _ (e.symm u)^n))).trace = (dyadic _ (eta _ (e.symm u)^n)).trace
    rw [← map_pow,trace_dyadic,trace_dyadic,dyadicCharacter_eta]
    exact congrArg (algebraMap ℤ_[2] ℚ_[2]) (dyadicCharacter_meridian V algebraic_zero_one hx g hd hd' n)
  obtain ⟨a,b,ha,hb,hc,hgen⟩ := Fricke.generators (planePoint x)
  have hd : Dense (Subgroup.closure {f a,f b} : Set ((model P).LoopCompletion x)) := by
    rw [← image_pair,← MonoidHom.map_closure,hgen]
    refine (dense_eta _).mono ?_
    rintro _ ⟨t,rfl⟩
    obtain ⟨u,rfl⟩ := e.symm.surjective t
    exact ⟨u,Subgroup.mem_top _,rfl⟩
  obtain ⟨c,hc',d,hd',hr⟩ := h
  have hu : ∃ u ∈ ({a,b,a*b} : Set _), Meridian c u := by
    have hh : c = none ∨ c = some 0 ∨ c = some 1 := by
      simpa [puncturePlaces,Fricke.points] using hc'
    rcases hh with rfl | rfl | rfl
    · exact ⟨a*b,by simp,hc⟩
    · exact ⟨b,by simp,hb⟩
    exact ⟨a,by simp,ha⟩
  obtain ⟨u,hu,hc₁⟩ := hu
  have hU (k : RiemannCover.galoisGroup (planePoint x)) : Reflection.Contracts (ρ (α k (f u)) - 1) :=
    contracts_of_meridian V algebraic_zero_one hx k (a := e.symm u) (by rwa [he])
      (by rwa [fixed_places hc']) hr
  have ha' := hp _ (by simp [puncturePlaces,Fricke.points]) a ha
  have hb' := hp _ (by simp [puncturePlaces,Fricke.points]) b hb
  have hc'' := hp _ (by simp [puncturePlaces]) _ hc
  rw [map_mul] at hc''
  apply funext
  refine Reflection.equal_three hτ hρ hd ha' hb' hc'' ⟨f u,?_,hU g,?_⟩
  · rcases hu with rfl | rfl | rfl <;> simp
  simpa only [map_one,MulAut.one_apply] using hU 1

include h in
theorem finite_traceOrbit_of_reflection :
    (traceOrbit (galoisAction algebraic_zero_one hx) (matrixTrace (V.dyadicPi x))).Finite := by
  refine (finite_singleton (matrixTrace (V.dyadicPi x))).subset ?_
  rintro _ ⟨g,rfl⟩
  exact invariant_of_reflection hx V h g

include h in
theorem hodgeReturns_of_reflection : HodgeReturns algebraic_zero_one hx V :=
  (finite_traceOrbit_iff_hodgeReturns _ _ _).mp (finite_traceOrbit_of_reflection hx V h)

end
end ZilberPink.Coordinates.AffineLine
