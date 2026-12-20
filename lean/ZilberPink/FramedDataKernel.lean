import ZilberPink.InfinitesimalSeparation

/-!
# Imposing additional regular tensor values on the level sets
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
variable {q k : ℕ} {f : Vec n → Vec q} {a : Vec n}
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {M : Vec n → Y}

variable [FiniteDimensional ℂ Y]

/-- Additional holomorphic observables with arithmetic regularity
can be held fixed with the monodromy. -/
def augment (M : Vec n → Y) (f : Vec n → Vec q) := fun t => (M t,f t)

theorem augmented_leaves {I : Type} [Fintype I] {A : Vec n → Matrix I (Fin n) ℂ}
    (hc : C.Regular) (hm : AnalyticAt ℂ M 0) (hA : ArithmeticKernel.Regular C A)
    (he : ∀ᶠ t in 𝓝 0, (fderiv ℂ M t).toLinearMap.ker = (A t).mulVecLin.ker)
    (hf : ∀ i, RegularOverAlgebraics C.g (fun t => f t i)) :
    ArithmeticLeaves C (augment M f) := by
  haveI := FiniteDimensional.complete ℂ Y
  have ha : AnalyticAt ℂ f 0 := analyticAt_pi_iff.mpr fun i => (hf i).analyticAt C.analytic
  let B := fun t => LinearMap.toMatrix' (fderiv ℂ f t).toLinearMap
  let H : Vec n → Matrix (I ⊕ Fin q) (Fin n) ℂ := fun t => Sum.elim (A t) (B t)
  have hH : ArithmeticKernel.Regular C H := by
    rintro (i | i) j
    · exact hA i j
    exact regular_jacobian hc hf i j
  apply arithmetic_leaves (M := augment M f) hc (hm.prod ha) hH
  filter_upwards [hm.eventually_analyticAt,ha.eventually_analyticAt,he] with t hm ha he
  have hd : fderiv ℂ (augment M f) t = (fderiv ℂ M t).prod (fderiv ℂ f t) :=
    (hm.differentiableAt.hasFDerivAt.prodMk ha.differentiableAt.hasFDerivAt).fderiv
  rw [hd]
  ext z
  have hj : (B t).mulVec z = fderiv ℂ f t z := LinearMap.toMatrix'_mulVec _ _
  change (fderiv ℂ M t z,fderiv ℂ f t z) = 0 ↔ (H t).mulVec z = 0
  constructor
  · intro h
    have h₁ : (A t).mulVec z = 0 := he.le (congrArg Prod.fst h)
    have h₂ : (B t).mulVec z = 0 := hj.trans (congrArg Prod.snd h)
    funext i
    rcases i with i | i
    · exact congrFun h₁ i
    exact congrFun h₂ i
  intro h
  have h₁ : (A t).mulVec z = 0 := funext fun i => congrFun h (.inl i)
  have h₂ : (B t).mulVec z = 0 := funext fun i => congrFun h (.inr i)
  exact Prod.ext (he.ge h₁) (hj.symm.trans h₂)

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
