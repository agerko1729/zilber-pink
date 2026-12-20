import ZilberPink.EllipticMotionRatio

/-!
# Analytic continuation of conjugated rational coefficients with arbitrary complex punctures
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open Matrix PathCover DiskFlow LogDegree OrbitDescent.Jet PlaneVariation FilteredLine.LineJet
namespace EllipticMotion
variable {x u : ℂ} {P : Finset ℂ} {σ : ArithmeticAut}

theorem congr_pair {f g a b : ℂ → ℂ} (h : GermPair σ f g)
    (hf : f =ᶠ[𝓝 0] a) (hg : g =ᶠ[𝓝 0] b) : GermPair σ a b :=
  ⟨h.left.congr hf,h.right.congr hg,fun n => by rw [← hf.iteratedDeriv_eq n,← hg.iteratedDeriv_eq n,h.derivatives]⟩

variable {r : ℕ} {A : ℂ → Mat r}

theorem regular_pair (hA : Regular P A) (hx : x ∉ P) (σ : ArithmeticAut) (i j : Fin r) :
    GermPair σ (fun t => A (x+t) i j) (fun t => conjugate σ A (σ x+t) i j) := by
  obtain ⟨m,q,hq⟩ := hA
  let p := (polePolynomial P)^m
  have hp (t) : p.eval t = poles P t ^ m := by simp only [p,Polynomial.eval_pow,eval_polePolynomial]
  have hn : p.eval x ≠ 0 := by rw [hp];exact pow_ne_zero _ ((poles_ne_zero _ _).mpr hx)
  have he (t) (ht : t ∉ P) : ratio (q i j) p t = A t i j := by rw [ratio,hp,hq t ht]
  have hy : σ x ∉ P.image σ := by simpa only [Finset.mem_image,σ.injective.eq_iff,exists_eq_right] using hx
  apply congr_pair (ratio_pair σ (q i j) p hn)
  · exact ((translate x).eventually ((isOpen_punctured P).eventually_mem hx)).mono fun _ ht => he _ ht
  filter_upwards [(translate (σ x)).eventually ((isOpen_punctured _).eventually_mem hy)] with t ht
  have hu : σ.symm (σ x+t) ∉ P := fun h => ht (Finset.mem_image.mpr ⟨_,h,σ.apply_symm_apply _⟩)
  exact congrArg σ (he _ hu)

theorem analytic_conjugates (hA : Regular P A) (σ : ArithmeticAut) :
    AnalyticOnNhd ℂ (conjugate σ A) (punctured (P.image σ)) := by
  intro w hw
  obtain ⟨x,rfl⟩ := σ.surjective w
  have hx : x ∉ P := fun h => hw (Finset.mem_image_of_mem _ h)
  apply frobenius_analytic
  refine analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => ?_
  have h := (regular_pair hA hx σ i j).right.comp_of_eq
    (show AnalyticAt ℂ (fun t : ℂ => t - σ x) (σ x) from analyticAt_id.sub analyticAt_const) (sub_self _)
  simpa only [Function.comp_def,add_sub_cancel] using h
end EllipticMotion
end
end ZilberPink.Fuchsian
