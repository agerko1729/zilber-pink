import ZilberPink.ParallelSpace

/-!
# Fixed algebraic equations across the family of slices
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CoverProjection

open Set Filter PrimeChart PathCover Function Topology
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {F : M.CoverProjection (d+1)} (A : ParallelSlices F.p) {hM : M.StableOverAlgebraics}
    (hF : F.Arithmetic hM)

open MvPolynomial PrimeChart.ArithmeticProjection

include hF

theorem Arithmetic.algebraic_horizontal (i : Fin (d+1)) : Algebraic (F.horizontal i) := by
  apply PolynomialOpen.algebraic_of_covariance
  intro σ v
  rw [eval_horizontal,eval_horizontal]
  exact eval_arithmetic σ _ (hF.2.1 i)

theorem Arithmetic.algebraic_pole : Algebraic F.pole :=
  Chow.algebraic_bind₁ hF.1 hF.algebraic_horizontal

theorem Arithmetic.algebraic_shift (i : Fin (d+1)) : Algebraic (F.shift A i) := by
  apply PolynomialOpen.algebraic_of_covariance
  intro σ v
  rw [eval_shift,eval_shift,eval_arithmetic σ _ (hF.algebraic_horizontal i),map_sub,map_mul,σ.fix (A.algebraic i)]
  rfl

theorem Arithmetic.invariant_position : Invariant (range (F.position A)) := by
  rintro σ _ ⟨u,rfl⟩
  let v : F.region := ⟨M.point (hM.act σ (M.value u.val)),hF.2.2 σ _ u.property⟩
  have he : M.chart F.j (M.value v.val) = σ ∘ M.chart F.j (M.value u.val) :=
    (hM.chart_act σ (F.coord_ne _ u.property)).2
  have ht : (F.proj v).val = σ ∘ (F.proj u).val := by
    ext i
    rw [comp_apply,F.eval_proj,F.eval_proj,he,eval_arithmetic σ _ (hF.2.1 i)]
  refine ⟨v,funext fun i => ?_⟩
  cases i using Fin.cases
  · simp only [position,Fin.cons_zero,comp_apply,ht,eval_arithmetic σ _ A.algebraic_param]
  exact congrFun he _

theorem Arithmetic.position_equations :
    ∃ D : Finset (Pol (n+1)), (∀ p ∈ D, Algebraic p) ∧
      ∀ v, v ∈ range (F.position A) ↔ eval v F.pole ≠ 0 ∧ ∀ p ∈ D, eval v p = 0 := by
  let Y := range (F.position A)
  let T := {p : Pol (n+1) | Algebraic p ∧ ∀ v ∈ Y, eval v p = 0}
  obtain ⟨D,hD,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset T).mp
    (show (Ideal.span T).FG from IsNoetherian.noetherian _)
  refine ⟨D,fun p hp => (hD hp).1,fun v => ⟨fun hv => ⟨((F.position_iff A v).mp hv).1,fun p hp => (hD hp).2 v hv⟩,?_⟩⟩
  rintro ⟨hp,hv⟩
  have hh : T ⊆ RingHom.ker (MvPolynomial.eval v) := by
    rw [← Submodule.span_le,he,Submodule.span_le]
    exact hv
  have ha (f : Pol (n+1)) (hf : ∀ u ∈ Y, eval u f = 0) : eval v f = 0 := by
    by_contra hn
    obtain ⟨p,ha,hp,hn⟩ := (hF.invariant_position A).separator hf hn
    exact hn (hh ⟨ha,hp⟩)
  apply (F.position_iff A _).mpr
  refine ⟨hp,ha _ (fun u hu => ((F.position_iff A _).mp hu).2.1),fun p hp => ?_⟩
  have h := ha (rename Fin.succ p) (fun u hu => by
    rw [eval_rename]
    exact ((F.position_iff A _).mp hu).2.2 p hp)
  rwa [eval_rename] at h

end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection
