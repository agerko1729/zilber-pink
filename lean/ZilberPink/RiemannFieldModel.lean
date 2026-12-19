import ZilberPink.RiemannFieldEquations
import ZilberPink.RiemannFieldConstants
import ZilberPink.RiemannDescentModel

/-!
# Defining equations and marked coordinates over the indicated field
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
namespace Model

variable {P : Finset ℂ} {z : punctured P} {n : ℕ} {M : Model P n}

open PrimeChart

def Defined (E : IntermediateField ℚ Kbar) (u : M.layer z) : Prop :=
  (∀ i, InField E (M.F.pos u.val i)) ∧
  ∃ F : Finset (Pol (n+1)), (∀ p ∈ F, ∀ e, InField E (p.coeff e)) ∧
    ∀ v, v ∈ range M.F.pos ↔ v 0 ∈ punctured P ∧ ∀ p ∈ F, MvPolynomial.eval v p = 0

variable [ConnectedSpace M.Ω]

theorem fixed_equations (B : Subgroup (ℂ ≃+* ℂ)) (h : ∀ σ ∈ B, M.Conjugate σ M) :
    ∃ F : Finset (Pol (n+1)), (∀ p ∈ F, FixedPoly B p) ∧
      ∀ v, v ∈ range M.F.pos ↔ v 0 ∈ punctured P ∧ ∀ p ∈ F, MvPolynomial.eval v p = 0 := by
  let S := range M.F.pos
  have hs : ∀ σ ∈ B, ∀ v ∈ S, σ ∘ v ∈ S := by
    rintro σ hσ _ ⟨x,rfl⟩
    exact (h σ hσ).exists_map x
  let T := {p : Pol (n+1) | FixedPoly B p ∧ ∀ v ∈ S, MvPolynomial.eval v p = 0}
  obtain ⟨F,hF,hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset T).mp
    (show (Ideal.span T).FG from IsNoetherian.noetherian _)
  refine ⟨F,fun _ hp => (hF hp).1,fun v => ⟨?_,?_⟩⟩
  · rintro ⟨u,rfl⟩
    exact ⟨(M.π u).property,fun _ hp => (hF hp).2 _ (mem_range_self u)⟩
  rintro ⟨hu,hv⟩
  have hk : T ⊆ RingHom.ker (MvPolynomial.eval v) := by
    rw [← Submodule.span_le,hspan,Submodule.span_le]
    exact hv
  have he : v ∈ M.F.affine := by
    refine ⟨fun p hp => ?_,(Energy.Characters.Equation.System.cut_ne_zero v).mpr hu⟩
    by_contra! hn
    obtain ⟨q,hq,hq',hneq⟩ := fixed_separator B hs hp hn
    exact hneq (hk ⟨hq,hq'⟩)
  exact M.F.realized ⟨v,he⟩

theorem defined_of_pointed (E : IntermediateField ℚ Kbar) (u : M.layer z)
    (hP : ∀ a ∈ P, IsAlgebraic ℚ a) (hz : IsAlgebraic ℚ z.val) (hE : E.fixingSubgroup ≤ galoisGroup z)
    (h : ∀ σ : baseAut z, σ.val ∈ fixingLifts z E → PointedFixed u σ) : Defined E u := by
  let B := fixingLifts z E
  obtain ⟨F,hf,hF⟩ := fixed_equations (M := M) B fun σ hσ => (h ⟨σ,hσ.1⟩ hσ).choose
  refine ⟨fun i => inField_of_fixed z E hP hz hE ?_,F,fun p hp e => inField_of_fixed z E hP hz hE ?_,hF⟩
  · intro σ hσ
    obtain ⟨b,hb⟩ := h ⟨σ,hσ.1⟩ hσ
    have h' := b.pos u.val
    rw [hb] at h'
    exact (congrFun h' i).symm
  intro σ hσ
  have he := congrArg (fun q : Pol (n+1) => q.coeff e) (hf p hp σ hσ)
  change (MvPolynomial.map σ.toRingHom p).coeff e = p.coeff e at he
  rwa [MvPolynomial.coeff_map] at he

end Model

end
end ZilberPink.RiemannCover
