import ZilberPink.AdjointMeridianSpectrum
import ZilberPink.AdjointMeridianDyadic
import ZilberPink.FrickeBlockArithmetic

/-! Complex block descriptions give arithmeticity of the dyadic trace on the thrice-punctured sphere. -/

namespace ZilberPink.GroupRigidity

open Set Filter Function Matrix Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open AffineLine Trace Arithmetic Fuchsian Fuchsian.FrickeBlock RiemannCover.Inertia
local notation "P" => Fricke.points
variable {x : Space P} {V : Variation (model P) r}
    (hx : IsAlgebraic ℚ (planePoint x).val)

theorem algebraic_dyadic_blocks (D : Description (V.algebraicMonodromy x))
    (f : ℚ_[2] →+* ℂ) (g : RiemannCover.galoisGroup (planePoint x)) (t : (model P).Loops x) :
    IsAlgebraic ℚ (f (matrixTrace (V.dyadicPi x) (galoisAction algebraic_zero_one hx g (eta _ t)))) := by
  let e := MulEquiv.ofBijective (planeLoops x) (planeLoops_bijective x)
  let l := (eta _).comp e.symm.toMonoidHom
  let σ := galoisAction algebraic_zero_one hx g
  let ρ := f.mapMatrix.toMonoidHom.comp ((V.dyadicPi x).comp (σ.toMonoidHom.comp l))
  have hρ (u) : ρ u ∈ V.algebraicMonodromy x := V.dyadicPi_mem_complex f (σ (l u))
  obtain ⟨a,b,h₁,h₂,h₃,hgen⟩ := Fricke.generators (planePoint x)
  have hj (i : Fin D.n) : IsAlgebraic ℚ ((D.E i).l (ρ (e t))).trace := by
    let τ := D.representation ρ hρ i
    have hm (q : Place) (hq : q.conjugate (RiemannCover.extension g).val = q)
        {u : FundamentalGroup (PathCover.punctured P) (planePoint x)} (hu : Meridian q u) :
        IsAlgebraic ℚ (τ u).trace ∧ IsAlgebraic ℚ (τ u).det := by
      have he : Meridian q (planeLoops x (e.symm u)) := by
        change Meridian q (e (e.symm u))
        rwa [e.apply_symm_apply]
      exact algebraic_block (D.E i) (D.preserves i _ (hρ u))
        (fun _ ht => algebraic_spectrum_meridian V f algebraic_zero_one hx g he (hq.symm ▸ he) ht)
    exact algebraic_words τ hgen (D.small i)
      (hm (some 1) (by simp [Place.conjugate]) h₁)
      (hm (some 0) (by simp [Place.conjugate]) h₂) (hm none rfl h₃).1
      (fun hi => ⟨D.orthogonal i hi _ (hρ a),D.orthogonal i hi _ (hρ b)⟩) (e t)
  have hh : IsAlgebraic ℚ (ρ (e t)).trace := by
    rw [D.trace_eq]
    exact mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).sum_mem fun i _ => mem_algebraicClosure_iff.mpr (hj i))
  change IsAlgebraic ℚ ((V.dyadicPi x (σ (eta _ (e.symm (e t))))).map f).trace at hh
  rw [e.symm_apply_apply] at hh
  change IsAlgebraic ℚ (f (V.dyadicPi x (σ (eta _ t))).trace)
  rwa [AddMonoidHom.map_trace]

theorem finite_traceOrbit_blocks (D : Description (RationalChange.l '' (V.monodromyGroup x : Set (RationalChange r)))) :
    (traceOrbit (galoisAction algebraic_zero_one hx) (matrixTrace (V.dyadicPi x))).Finite := by
  obtain ⟨f⟩ := padic_complex_embedding 2
  apply finite_traceOrbit_of_algebraic algebraic_zero_one hx f
  exact algebraic_dyadic_blocks hx (D.extend (by rintro _ ⟨e,_,rfl⟩;exact e.det_left_ne_zero)) f

end
end ZilberPink.GroupRigidity
