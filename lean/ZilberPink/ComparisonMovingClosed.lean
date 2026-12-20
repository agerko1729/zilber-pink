import ZilberPink.ComparisonOrbitGraph
import ZilberPink.PeriodRationalGeneric

/-!
# Closed tests on tuples of scalar graphs

Classical continuity and Zariski closed scalar graphs ensure
Zariski closedness for polynomial tests in the joint values.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open MvPolynomial Set TopologicalSpace
noncomputable section

variable {X : Type} [TopologicalSpace X] {I : Type} [Finite I] {n : ℕ}
    {M : ProjectiveModel X n} {F : X → I → ℂ}

theorem isClosed_polynomial_of_graphs (hF : ∀ i, IsClosed (M.scalarGraph (fun x => F x i)))
    (hc : Continuous (F ∘ M.value)) (p : MvPolynomial I ℂ) : IsClosed {x | eval (F x) p = 0} := by
  classical
  letI := M.noetherian
  let A := {x | eval (F x) p = 0}
  have ho : IsClosed (M.value ⁻¹' A) := isClosed_eq (p.continuous_eval.comp hc) continuous_const
  have wf : WellFounded ((· < ·) : Closeds X → Closeds X → Prop) := wellFounded_lt
  suffices ∀ Z : Closeds X, IsClosed ((Z : Set X) ∩ A) by
    simpa using this ⟨univ,isClosed_univ⟩
  intro Z
  induction Z using wf.induction with
  | h Z ih =>
    by_cases hir : IsIrreducible (Z : Set X)
    swap
    · obtain ⟨S,hs,hc,hi,he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible Z.isClosed
      rw [he,sUnion_eq_biUnion,iUnion_inter]
      simp_rw [iUnion_inter]
      apply hs.isClosed_biUnion
      intro B hB
      have hl : B ⊂ (Z : Set X) :=
        lt_of_le_of_ne (he.symm ▸ subset_sUnion_of_mem hB) fun e => hir (e ▸ hi B hB)
      exact ih ⟨B,hc B hB⟩ hl
    let Y : Subvariety X := ⟨Z,hir,Z.isClosed⟩
    obtain ⟨y,hy⟩ := hir.nonempty
    have hj : ∃ j, M.rep y j ≠ 0 := by
      by_contra! h
      exact M.nonzero y (funext h)
    obtain ⟨j,hj⟩ := hj
    obtain ⟨U,a,b,hU,⟨z,hz,hz'⟩,he⟩ := ScalarEquations.simultaneous
      (fun i => scalarEquations_of_isClosed (hF i)) (Y:=Y) ⟨y,hy,hj⟩
    obtain ⟨q,d,hq⟩ := ratio_of_polynomial ((Y : Set X) ∩ U) (M.chart j) F
      (fun i => ⟨a i,b i,fun x hx => (he x hx).2 i⟩) p
    let D := {x | M.rep x j ≠ 0 → eval (M.chart j x) q = 0}
    have hD : IsClosed D := M.isClosed_chart_equation j q
    have hv (x) (hx : x ∈ (Y : Set X) ∩ U) : x ∈ A ↔ x ∈ D := by
      change eval (F x) p = 0 ↔ _
      rw [(hq _ hx).2,div_eq_zero_iff,or_iff_left (hq _ hx).1]
      exact ⟨fun h _ => h,fun h => h (he _ hx).1⟩
    by_cases ht : (Y : Set X) ⊆ D ∪ Uᶜ
    · have hl : (Y : Set X) \ Uᶜ ⊆ A := by
        rintro x ⟨hx,hh⟩
        exact (hv _ ⟨hx,not_not.mp hh⟩).mpr ((ht hx).resolve_right hh)
      have ha : (Z : Set X) ⊆ A := by
        intro x hx
        have hr := closure_minimal (preimage_mono hl : M.value ⁻¹' _ ⊆ M.value ⁻¹' A) ho
        rw [M.closure_diff hU.isClosed_compl (fun h => h hz hz')] at hr
        exact hr (show M.point x ∈ M.value ⁻¹' (Y : Set X) from hx)
      rw [inter_eq_left.mpr ha]
      exact Z.isClosed
    let E : Closeds X := ⟨(Z : Set X) ∩ (D ∪ Uᶜ),Z.isClosed.inter (hD.union hU.isClosed_compl)⟩
    have hl : E < Z := lt_of_le_of_ne inter_subset_left (fun he => ht (by
      intro x hx
      exact (show x ∈ (E : Set X) from he.symm ▸ (show x ∈ (Z : Set X) from hx)).2))
    have eq : (Z : Set X) ∩ A = (E : Set X) ∩ A := by
      refine Subset.antisymm ?_ (inter_subset_inter_left _ hl.le)
      rintro x ⟨hx,ha⟩
      by_cases hu : x ∈ U
      · exact ⟨⟨hx,Or.inl ((hv _ ⟨hx,hu⟩).mp ha)⟩,ha⟩
      exact ⟨⟨hx,Or.inr hu⟩,ha⟩
    rw [eq]
    exact ih E hl

theorem exists_arithmetic_generic_avoiding [IrreducibleSpace X] (M : ProjectiveModel X n) (Y : Subvariety X)
    (E : Set (Set X)) (hE : E.Countable) (hc : ∀ D ∈ E, IsClosed D) :
    ∃ x ∈ (Y : Set X), (Y : Set X) ⊆ M.arithmeticClosure {x} ∧ ∀ D ∈ E, x ∈ D → (Y : Set X) ⊆ D := by
  letI := M.locallyCompactSpace_points
  let S := {D ∈ E | ¬ (Y : Set X) ⊆ D}
  obtain ⟨x,hx,hh⟩ := M.exists_avoiding_countable Y
    ((M.arithmeticExceptional_countable (Y : Set X)).union (hE.mono (show S ⊆ E from fun _ h => h.1))) (by
      rintro D (h|h)
      · exact ⟨M.isClosed_of_described h.1,h.2⟩
      exact ⟨hc _ h.1,h.2⟩)
  refine ⟨x,hx,?_,fun D hD hz => ?_⟩
  · rw [M.arithmeticClosure_singleton_eq hx (by rintro ⟨D,hD,hx⟩; exact hh ⟨D,Or.inl hD,hx⟩)]
    exact M.subset_arithmeticClosure _
  by_contra hn
  exact hh ⟨D,Or.inr ⟨hD,hn⟩,hz⟩

end
end ZilberPink.Coordinates.ProjectiveModel
