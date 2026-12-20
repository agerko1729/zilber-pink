import ZilberPink.BBTQuasiBranch

/-!
# The modular invariant separates nearby period classes away from two values
-/

namespace ZilberPink.Legendre.Modular

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts DomainQuotient
open scoped Matrix.Norms.Elementwise

theorem injOn_frameJ {Γ : Subgroup (RationalChange 2)} (hΓ : Γ ≤ level)
    {D : Set Flags} (hD : LocallySaturated Γ D) (j : DomainQuotient Γ D → ℂ)
    (hj : ∀ B : D, j (DomainQuotient.project B) = frameJ B.val.val)
    {y : DomainQuotient Γ D} (h₀ : j y ≠ 0) (h₁ : j y ≠ 1728) :
    ∃ U ∈ 𝓝 y, InjOn j U := by
  obtain ⟨B,rfl⟩ := surjective_project y
  rw [hj] at h₀ h₁
  let t (C : D) := slope C.val.val
  have hz := (upper_column B.val.property).2
  have ha := Delta.modular_J.analytic (t B) hz
  have hd := deriv_J_ne hz h₀ h₁
  obtain ⟨g,hg⟩ : ∃ g : ℂ → ℂ, ∀ᶠ z in 𝓝 (t B), g (Delta.J z) = z :=
    ⟨_,ha.hasStrictDerivAt.eventually_left_inverse hd⟩
  have ht : ContinuousAt t B := ((analytic_slope B.val.property).continuousAt.comp
    continuous_subtype_val.continuousAt).comp continuous_subtype_val.continuousAt
  have ho := DomainQuotient.isOpenQuotientMap (fun _ he => (hΓ he).2) hD
  refine ⟨_,ho.isOpenMap.image_mem_nhds (ht.tendsto.eventually hg),?_⟩
  rintro _ ⟨C,hC,rfl⟩ _ ⟨E,hE,rfl⟩ he
  rw [hj,hj] at he
  have h : t C = t E := hC.symm.trans ((congrArg g (add_right_cancel he)).trans hE)
  apply Subtype.ext
  apply (PolarizedQuotient.mk_eq_iff Γ C.val E.val).mpr
  refine ⟨1,Γ.one_mem,fun p => ?_⟩
  rw [RationalChange.one_l,show (1 : Mat 2).mulVec = id from funext Matrix.one_mulVec,image_id]
  exact (steps_iff_slope E.val.property C.val.property).mpr h.symm p

end
end ZilberPink.Legendre.Modular
