import ZilberPink.GaugeFamilyDensity

/-!
# A local left inverse in equal dimensions gives a local right inverse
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

open ConstantRank
variable {q k : ℕ} {f : Vec n → Vec q}
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {M : Vec n → Y}

variable {a : Vec k} {b : Vec q} {F : Vec k → Vec q} {G : Vec q → Vec k}

theorem inverse_in_dimension (hF : AnalyticAt ℂ F a) (hG : AnalyticAt ℂ G b) (he : F a = b)
    (h : ∀ᶠ t in 𝓝 a, G (F t) = t) :
    k ≤ q ∧ (q ≤ k → ∀ᶠ t in 𝓝 b, F (G t) = t) := by
  subst b
  let T := fderiv ℂ F a
  have hd := (hG.differentiableAt.hasFDerivAt.comp a hF.differentiableAt.hasFDerivAt)
  have hh : id =ᶠ[𝓝 a] G ∘ F := h.mono fun _ he => he.symm
  have hv := (hd.congr_of_eventuallyEq hh).unique (hasFDerivAt_id a)
  have hT : Function.LeftInverse (fderiv ℂ G (F a)) T := fun v => DFunLike.congr_fun hv v
  have hi : Injective T.toLinearMap := hT.injective
  have ha : k ≤ q := by simpa using LinearMap.finrank_le_finrank_of_injective hi
  refine ⟨ha,fun hq => ?_⟩
  have hr : Module.finrank ℂ (Vec k) = Module.finrank ℂ (Vec q) := by simp [le_antisymm ha hq]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp hi
  let e := (LinearEquiv.ofBijective T.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv
  have hD : HasStrictFDerivAt F e.toContinuousLinearMap a := hF.hasStrictFDerivAt
  filter_upwards [hD.eventually_right_inverse,hD.localInverse_tendsto.eventually h] with z hh he
  rw [hh] at he
  rw [he,hh]

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
