import ZilberPink.InfinitesimalAmbient

/-!
# Computing the full differential of the universal split equation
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

variable (w v : Space d l)

theorem central_clears (h : scalarPart w = polePolynomial P) :
    Clears P 1 (matrixPart w) (fun z => system d l (w,z)) := by
  intro t ht
  simp only [system,h,eval_polePolynomial,pow_one,smul_smul,mul_inv_cancel₀ ((poles_ne_zero _ _).mpr ht),one_smul]

theorem matrix_profile : Profile d ((l:ℤ)-1) (matrixPart w) :=
  profile_assemble (fun j => w (.inr (.inl j)))

theorem velocity_profile : Profile d (2*(l:ℤ)-1) (velocity (scalarPart w) (matrixPart w) v) := by
  have hd (u : Space d l) : scalarPart u ≠ 0 → ((scalarPart u).natDegree:ℤ) ≤ l := by
    intro _
    have hk : (scalarPart u).natDegree ≤ l := Family.poly_degree (u ∘ Sum.inl)
    exact_mod_cast hk
  rw [velocity,show 2*(l:ℤ)-1=l+(l-1) by ring]
  exact ((matrix_profile v).smul (hd w)).sub ((matrix_profile w).smul (hd v))

theorem velocity_clears (h : scalarPart w = polePolynomial P) :
    Clears P 2 (velocity (scalarPart w) (matrixPart w) v) (fun z => fderiv ℂ (system d l) (w,z) (v,0)) := by
  let c := fun t : ℂ => w + t • v
  let u : ℂ → Family.Scalar (l+1) := fun t j => c t (.inl j)
  let f : ℂ → Columns d ((l:ℤ)-1) → ℂ := fun t j => c t (.inr (.inl j))
  have hc : c 0 = w := by simp [c]
  have hd : HasDerivAt c v 0 := by simpa only [one_smul] using ((hasDerivAt_id' (0:ℂ)).smul_const v).const_add w
  have ha (j : Slots d l) : AnalyticAt ℂ (fun t => c t j) 0 := analyticAt_const.add (analyticAt_id.mul analyticAt_const)
  have hb (j : Slots d l) : deriv (fun t => c t j) 0 = v j := by
    change deriv (fun t => w j + t * v j) 0 = v j
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℂ)).mul_const (v j)).const_add (w j)).deriv
  have hu : Family.RegularAt u 0 := fun j => ha (.inl j)
  have hf : Family.RegularAt f 0 := fun j => ha (.inr (.inl j))
  have h₀ : Family.poly (u 0) = scalarPart w := congrArg scalarPart hc
  have h₁ : assemble d (l-1) (f 0) = matrixPart w := congrArg matrixPart hc
  have h₂ : Family.speed u 0 = v ∘ Sum.inl := funext fun j => hb (.inl j)
  have h₃ : Family.speed f 0 = fun j => v (.inr (.inl j)) := funext fun j => hb (.inr (.inl j))
  have he : Family.differential u f 0 = velocity (scalarPart w) (matrixPart w) v := by
    rw [Family.differential,h₀,h₁,h₂,h₃];rfl
  intro t ht
  have hD := h₀.trans h
  have H : parameterDerivative (Family.system u f) 0 t = fderiv ℂ (system d l) (w,t) (v,0) :=
    (parameter_deriv (Family.system_analytic hu hf hD ht)).unique
      ((analytic_system h ht).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _
        (hd.prodMk (hasDerivAt_const (0:ℂ) t)) (by simp [hc]))
  rw [← he,Family.differential_clears hu hf hD t ht,H]

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
