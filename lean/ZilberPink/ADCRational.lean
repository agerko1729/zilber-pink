import ZilberPink.ADCEquations
import ZilberPink.ADCUltra
import ZilberPink.ADCHorizontal

/-!
# Rationality on irreducible subvarieties

Equations defining the graph determine a rational expression
on a nonempty relative open of each subvariety. For a matrix
all entries admit expressions on the same open.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set MvPolynomial
open scoped Matrix.Norms.Frobenius

variable {X K : Type} [TopologicalSpace X] [Field K] {n d : ℕ} {M : ProjectiveModel X n}
  {α : K →+* ℂ} {Y : Subvariety X} {f : X → ℂ} {j : Fin n}

private theorem isOpen_denominator (M : ProjectiveModel X n) (j : Fin n) (α : K →+* ℂ)
    (q : MvPolynomial (Fin n) K) : IsOpen {x | M.rep x j ≠ 0 ∧ eval₂ α (M.chart j x) q ≠ 0} := by
  have h := (M.isClosed_chart_equation j (map α q)).isOpen_compl
  convert h using 1
  ext x
  simp only [mem_setOf_eq,mem_compl_iff,eval_map,Classical.not_imp]

theorem ScalarEquations.rational_on (h : M.ScalarEquations f α) (hj : ∃ x ∈ (Y : Set X), M.rep x j ≠ 0) :
    ∃ a b : MvPolynomial (Fin n) K, (∃ x ∈ (Y : Set X), M.rep x j ≠ 0 ∧ eval₂ α (M.chart j x) b ≠ 0) ∧
      ∀ x ∈ (Y : Set X), M.rep x j ≠ 0 → eval₂ α (M.chart j x) b ≠ 0 →
        f x = eval₂ α (M.chart j x) a / eval₂ α (M.chart j x) b := by
  obtain ⟨E,hE⟩ := h j
  obtain ⟨a,b,⟨x,⟨hx,hx'⟩,hb⟩,hh⟩ := Specialization.ratio_of_irreducible Y.isIrreducible
    (M.isOpen_chartDomain j) hj (fun x => eval₂Hom α (M.chart j x)) (M.isOpen_denominator j α)
    f E (fun y hy => hE y hy.2)
  exact ⟨a,b,⟨x,hx,hx',hb⟩,fun y hy hy' => hh y ⟨hy,hy'⟩⟩

theorem rational_of_closed_graph (h : IsClosed (M.scalarGraph f)) (hj : ∃ x ∈ (Y : Set X), M.rep x j ≠ 0) :
    ∃ a b : MvPolynomial (Fin n) ℂ, (∃ x ∈ (Y : Set X), M.rep x j ≠ 0 ∧ eval (M.chart j x) b ≠ 0) ∧
      ∀ x ∈ (Y : Set X), M.rep x j ≠ 0 → eval (M.chart j x) b ≠ 0 →
        f x = eval (M.chart j x) a / eval (M.chart j x) b :=
  (scalarEquations_of_isClosed h).rational_on hj

theorem ScalarEquations.simultaneous {ι : Type} [Finite ι] {F : ι → X → ℂ} (h : ∀ i, M.ScalarEquations (F i) α)
    (hj : ∃ x ∈ (Y : Set X), M.rep x j ≠ 0) :
    ∃ (U : Set X) (a b : ι → MvPolynomial (Fin n) K), IsOpen U ∧ ((Y : Set X) ∩ U).Nonempty ∧
      ∀ x ∈ (Y : Set X) ∩ U, M.rep x j ≠ 0 ∧ ∀ i, eval₂ α (M.chart j x) (b i) ≠ 0 ∧
        F i x = eval₂ α (M.chart j x) (a i) / eval₂ α (M.chart j x) (b i) := by
  classical
  letI := Fintype.ofFinite ι
  choose a b hn he using fun i => (h i).rational_on hj
  let D := {x | M.rep x j ≠ 0}
  let V := fun i => {x | M.rep x j ≠ 0 ∧ eval₂ α (M.chart j x) (b i) ≠ 0}
  have ho i : IsOpen (V i) := M.isOpen_denominator j α (b i)
  have H (s : Finset ι) : ∃ U : Set X, IsOpen U ∧ ((Y : Set X) ∩ U).Nonempty ∧ U ⊆ D ∧ ∀ i ∈ s, U ⊆ V i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨D,M.isOpen_chartDomain j,hj,Subset.rfl,by simp⟩
    | insert i s _ ih =>
      obtain ⟨U,hU,hu,hD,hs⟩ := ih
      refine ⟨U ∩ V i,hU.inter (ho i),Y.isIrreducible.2 _ _ hU (ho i) hu (hn i),inter_subset_left.trans hD,
        fun k hk => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact inter_subset_right
      exact inter_subset_left.trans (hs k hk)
  obtain ⟨U,hU,hu,hD,hs⟩ := H Finset.univ
  refine ⟨U,a,b,hU,hu,fun x hx => ⟨hD hx.2,fun i => ?_⟩⟩
  obtain ⟨h₁,h₂⟩ := hs i (Finset.mem_univ _) hx.2
  exact ⟨h₂,he i x hx.1 h₁ h₂⟩

theorem MeromorphicEnds.rational_matrix {F : X → Mat d} (hm : M.MeromorphicEnds F)
    (hf : ∀ x, M.GermAnalytic F x) (hj : ∃ x ∈ (Y : Set X), M.rep x j ≠ 0) :
    ∃ (U : Set X) (a b : Fin d × Fin d → MvPolynomial (Fin n) ℂ), IsOpen U ∧ ((Y : Set X) ∩ U).Nonempty ∧
      ∀ x ∈ (Y : Set X) ∩ U, M.rep x j ≠ 0 ∧ ∀ i, eval (M.chart j x) (b i) ≠ 0 ∧
        F x i.1 i.2 = eval (M.chart j x) (a i) / eval (M.chart j x) (b i) :=
  ScalarEquations.simultaneous (fun i : Fin d × Fin d => scalarEquations_of_isClosed (hm.isClosed_entryGraph hf i.1 i.2)) hj

end ZilberPink.Coordinates.ProjectiveModel
