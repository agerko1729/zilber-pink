import ZilberPink.HeckeDegreeLocus

/-!
# Eliminating a thin image over the algebraic numbers

One polynomial of bounded arithmetic cost works throughout the
component. For any pair of Legendre invariants with thin image
this bounds matches at all transcendental pairs on the component.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set Precision MvPolynomial
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n m : ℕ} {M : ProjectiveModel X n}
    {L : Ultrafilter ℕ} {u k : ℕ → ℕ} {Z : ℕ → Subvariety X} {x : ℕ → X} {j : Fin n}

local notation "K" => algebraicClosure ℚ ℂ
local notation "ι" => algebraMap K ℂ

theorem ScalarEquations.equivariant_of_algebraic {f : X → ℂ} (h : M.ScalarEquations f ι)
    (hM : M.StableOverAlgebraics) (σ : ArithmeticAut) (x : X) : f (hM.act σ x) = σ (f x) := by
  obtain ⟨j,hj⟩ : ∃ j, M.rep x j ≠ 0 := by
    by_contra! he
    exact M.nonzero x (funext he)
  obtain ⟨E,hE,he⟩ := h.finite_graph j
  have ht := hM.chart_act σ hj
  apply Eq.symm
  refine (he _ ht.1 _).mpr fun p hp => ?_
  rw [ht.2,← Fin.comp_cons,eval_arithmetic σ _ (hE p hp),(he _ hj _).mp rfl p hp,map_zero]

theorem StableOverAlgebraics.thin_image_equation [IrreducibleSpace X] (hM : M.StableOverAlgebraics)
    {f : X → Vec m} (hf : ∀ i, M.ScalarEquations (fun v => f v i) ι) (hc : Continuous (f ∘ M.value)) :
    ∃ N : ℕ, ∀ (k : ℕ) (Y : Subvariety X), Y ∈ M.chartBounded k → interior (f '' (Y : Set X)) = ∅ →
      ∃ p ∈ tests (Fin m) ((2+k)^N), p ≠ 0 ∧ ∀ x ∈ (Y : Set X), eval (f x) p = 0 := by
  obtain ⟨N,hN⟩ := hM.image_equation_bound hf
  refine ⟨N,fun k Y hY ht => ?_⟩
  obtain ⟨x,hx,he⟩ := M.exists_arithmetic_generic Y
  have hi : f '' (Y : Set X) ∉ 𝓝 (f x) := by rw [← mem_interior_iff_mem_nhds,ht]; simp
  obtain ⟨p,hp,hn,hv⟩ := hN k Y x hY hx he hi
  refine ⟨p,hp,hn,?_⟩
  let A := M.value ⁻¹' (Y : Set X)
  let D := {t : A | eval (f (M.value t.val)) p = 0}
  have hv' : Continuous (fun t : A => f (M.value t.val)) := hc.comp continuous_subtype_val
  have hd : IsClosed D := isClosed_eq (p.continuous_eval.comp hv') continuous_const
  have hsub : {t : A | ∃ σ, hM.act σ x = M.value t.val} ⊆ D := by
    rintro t ⟨σ,hσ⟩
    have hr : f (hM.act σ x) = σ ∘ f x := funext fun i => (hf i).equivariant_of_algebraic hM σ x
    change eval (f (M.value t.val)) p = 0
    rw [← hσ,hr,eval_arithmetic σ _ ((exists_test_iff p).mp ⟨_,hp⟩),hv,map_zero]
  intro y hy
  let t : A := ⟨M.point y,hy⟩
  change t ∈ D
  exact closure_minimal hsub hd (hM.dense_generic_orbit Y hx he t)

end
end ZilberPink.Coordinates.ProjectiveModel

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates Set AffineLine Factors
noncomputable section

variable {X I : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {f : I → X → Space twice}
local notation "ι" => algebraMap (algebraicClosure ℚ ℂ) ℂ

open scoped Topology

theorem ArithmeticParameters.thin_index [IrreducibleSpace X] {hM : M.StableOverAlgebraics}
    (h : ArithmeticParameters hM f) (i j : I) :
    ∃ N : ℕ, ∀ {Y : Subvariety X}, Chow.DefinedOverAlgebraics M.chow (Y : Set X) →
      interior (jPair f i j '' (Y : Set X)) = ∅ → ∀ x ∈ (Y : Set X),
      (¬ IsAlgebraic ℚ (values f x i) ∨ ¬ IsAlgebraic ℚ (values f x j)) →
        matchIndex (values f x i) (values f x j) ≤ (2+M.chartCost Y)^N := by
  have hc (l : I) : Continuous (fun t : M.Points => jInvariant (values f (M.value t) l)) := by
    change Continuous (jCoord ∘ (regular_jMap.comp (h.regular l)).onPoints)
    exact jCoord.continuous.comp (regular_jMap.comp (h.regular l)).onPoints.continuous
  have hf : Continuous (jPair f i j ∘ M.value) := continuous_pi fun l => by
    fin_cases l
    · exact hc i
    · exact hc j
  have ha (l : Fin 2) : M.ScalarEquations (fun x => jPair f i j x l) ι := by
    fin_cases l
    · exact h.j_equations i
    · exact h.j_equations j
  obtain ⟨N,hN⟩ := hM.thin_image_equation ha hf
  refine ⟨N,fun {Y} hY hi x hx ht => ?_⟩
  obtain ⟨p,hp,hn,he⟩ := hN _ Y ((M.chartCost_le_iff hY _).mp le_rfl) hi
  exact ((matchIndex_le_degree ht hn ((Precision.exists_test_iff p).mp ⟨_,hp⟩) (he x hx)).trans
    (p.degreeOf_le_totalDegree 1)).trans (Precision.totalDegree_le_of_test hp)

end
end ZilberPink.Legendre.IsogenyHeight
