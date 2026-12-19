import ZilberPink.ABGMatrix
import Mathlib.RingTheory.Localization.Module

/-!
# A monomial basis for the dyadic function lattice

Evaluation of this basis in the dyadic fraction field
gives an independent family of rational monomials.
-/

namespace ZilberPink.DyadicOrbit.MatrixRows

open Set Module MvPolynomial
noncomputable section

local notation "R" => ℤ_[2]
local notation "K" => ℚ_[2]
variable {Γ : Type} [Group Γ] {r : ℕ} (τ : Γ →* Matrix (Fin r) (Fin r) R) (d : ℕ)
local notation "I" => Fin r × Fin r
local notation "E" => lattice τ d

theorem exists_monomials :
    ∃ v : Fin (finrank R E) → I →₀ ℕ, (∀ i, (v i).sum (fun _ e => e) ≤ d) ∧
      LinearIndependent K (fun i g =>
        eval₂ (algebraMap ℚ K) (coordinates ((τ g).map (algebraMap R K))) (monomial (v i) 1)) := by
  classical
  let L := restriction τ d
  let S : Set (I →₀ ℕ) := {a | a.sum (fun _ e => e) ≤ d}
  let u := fun a : S => (⟨monomial a.val 1,(monomial_mem_restrictSupport R).mpr (.inl a.property)⟩ :
    restrictTotalDegree I R d)
  have hu : Submodule.span R (range u) = ⊤ := by
    let D := restrictTotalDegree I R d
    have he : (Submodule.span R (range u)).map D.subtype = D := by
      rw [Submodule.map_span,← range_comp]
      conv_rhs => rw [show D = restrictSupport R S from rfl,restrictSupport_eq_span]
      congr 1
      ext y
      exact ⟨fun ⟨a,ha⟩ => ⟨a.val,a.property,ha⟩,fun ⟨a,ha,he⟩ => ⟨⟨a,ha⟩,he⟩⟩
    apply top_unique
    intro x _
    have hh : x.val ∈ (Submodule.span R (range u)).map D.subtype := he.symm ▸ x.property
    obtain ⟨y,hy,he⟩ := hh
    exact (Subtype.ext he : y = x) ▸ hy
  let w : S → E := L.rangeRestrict ∘ u
  have hw : Submodule.span R (range w) = ⊤ := by
    change Submodule.span R (range (L.rangeRestrict ∘ u)) = ⊤
    rw [range_comp,Submodule.span_image,hu,Submodule.map_top,LinearMap.range_rangeRestrict]
  letI := Module.finitePresentation_of_finite R E
  obtain ⟨κ,g,b,he⟩ := Module.exists_basis_of_span_of_flat w hw
  let f := (finBasis R E).indexEquiv b
  let v := fun i => (g (f i)).val
  refine ⟨v,fun i => (g (f i)).property,?_⟩
  let F : E →ₗ[R] (Γ → K) := (LinearMap.pi fun j =>
    (Algebra.linearMap R K).comp (LinearMap.proj j)).comp (lattice τ d).subtype
  have hi : Function.Injective F := by
    intro x y he
    exact Subtype.ext (funext fun j => (IsFractionRing.injective R K) (congrFun he j))
  have hl := (LinearIndependent.iff_fractionRing R K).mp
    ((b.linearIndependent.comp f f.injective).map' F (LinearMap.ker_eq_bot.mpr hi))
  have heq : (F ∘ b ∘ f) = fun i j =>
      eval₂ (algebraMap ℚ K) (coordinates ((τ j).map (algebraMap R K))) (monomial (v i) 1) := by
    funext i j
    change F (b (f i)) j = _
    rw [he]
    change algebraMap R K (eval (coordinates (τ j)) (monomial (v i) 1)) = _
    rw [eval₂_comp,eval₂_monomial,eval₂_monomial,map_one (algebraMap R K),map_one (algebraMap ℚ K)]
    rfl
  rwa [heq] at hl

end
end ZilberPink.DyadicOrbit.MatrixRows
