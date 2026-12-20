import ZilberPink.ArithmeticProjection
import ZilberPink.InfinitesimalChartLeaves

/-!
# Regular equations for the tangent distribution
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}


variable {n h : ℕ} {p : Vec h} {C : Specialization.Chart p n}
    {g : Vec n → Space d l} {u : Vec n → Fin l → ℂ} {x : ℂ}
local notation "k₀" => algebraicClosure ℚ ℂ

open ArithmeticKernel
variable {q : ℕ} {f : Vec n → Vec q}

theorem regular_jacobian (hc : C.Regular) (hf : ∀ i, RegularOverAlgebraics C.g (fun t => f t i)) :
    ArithmeticKernel.Regular C (fun t => LinearMap.toMatrix' (fderiv ℂ f t).toLinearMap) := by
  intro i j
  have ha : AnalyticAt ℂ f 0 := analyticAt_pi_iff.mpr fun i => (hf i).analyticAt C.analytic
  obtain ⟨p,q',h⟩ := hc.partial_of_regular (hf i) j
  refine ⟨p,q',?_⟩
  filter_upwards [h,ha.eventually_analyticAt] with t ht hk
  let L : Vec q →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have he : fderiv ℂ (fun t => f t i) t = L.comp (fderiv ℂ f t) :=
    (L.hasFDerivAt.comp t hk.differentiableAt.hasFDerivAt).fderiv
  refine ⟨ht.1,?_⟩
  rw [← ht.2,he,LinearMap.toMatrix'_apply]
  rfl

/-- The matrix defining the distribution has entries regular in
the ambient arithmetic chart coordinates. -/
theorem regular_tangent (hc : C.Regular) (hg : ∀ i, RegularOverAlgebraics C.g (fun t => g t i))
    (hu : ∀ i, RegularOverAlgebraics C.g (fun t => u t i)) (hx : IsAlgebraic ℚ x)
    (hd : (framePart (g 0)).det ≠ 0) :
    ∃ A : Vec n → Matrix (Tests d l) (Fin n) ℂ, ArithmeticKernel.Regular C A ∧ ∀ t, (A t).mulVecLin = tangentMap g x t := by
  let R := MvPolynomial (Sample d l n) k₀
  let e := fun t => MvPolynomial.eval₂Hom (algebraMap k₀ ℂ) (packed g u x t)
  let v : Parameters d l → R := fun i => MvPolynomial.X (.inr (.inr (.inl i)))
  let J : Matrix (Slots d l) (Fin n) R := fun i j => MvPolynomial.X (.inr (.inr (.inr (i,j))))
  have hv t : e t ∘ v = point (g t) x := funext fun _ => MvPolynomial.eval₂_X ..
  have hJ t : J.map (e t) = jacobian g t := Matrix.ext fun _ _ => MvPolynomial.eval₂_X ..
  refine ⟨fun t => (kernelMatrix v J).map (e t),fun i j => ?_,fun t => lift_kernel (e t) (hv t) (hJ t)⟩
  exact RegularOverAlgebraics.eval_regular (packed_regular hc hg hu hx hd) (kernelMatrix v J i j)

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
