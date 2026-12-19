import ZilberPink.ACPLocus

/-!
# An omitted point of a finite projection

The complement of a proper classically closed plot-analytic
set is dense. In an evenly covered neighborhood intersect
its finitely many dense open inverse images.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter Energy.Hermitian Energy.Hermitian.EndCover
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n} {S : Set X}

private theorem common_point {T I : Type} [TopologicalSpace T] [Nonempty T] [Finite I]
    (U : I → Set T) (ho : ∀ i, IsOpen (U i)) (hd : ∀ i, Dense (U i)) : ∃ t, ∀ i, t ∈ U i := by
  classical
  letI := Fintype.ofFinite I
  have h (s : Finset I) : Dense (⋂ i ∈ s, U i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s _ ih =>
      rw [Finset.set_biInter_insert]
      exact (hd i).inter_of_isOpen_left ih (ho i)
  obtain ⟨t,ht⟩ := (h Finset.univ).nonempty
  exact ⟨t,fun i => mem_iInter₂.mp ht i (Finset.mem_univ i)⟩

private theorem missing_fiber {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {p : A → B}
    (hc : IsCoveringMap p) {b : B} (hf : (p ⁻¹' {b}).Finite) {D : Set A} (hd : Dense D) (ho : IsOpen D) :
    ∃ u, p ⁻¹' {u} ⊆ D := by
  obtain ⟨hi,U,hb,hU,_,E,hE⟩ := hc b
  letI := hi
  letI := hf.to_subtype
  letI : Nonempty U := ⟨⟨b,hb⟩⟩
  let L := fun i (t : U) => (E.symm (t,i)).val
  have hl i : Continuous (L i) :=
    continuous_subtype_val.comp (E.symm.continuous.comp (continuous_id.prodMk continuous_const))
  have he i : IsOpenMap (L i) := by
    have hj : IsOpenMap (fun t : U => (t,i)) := by
      intro S hS
      have ht : (fun t : U => (t,i)) '' S = S ×ˢ {i} := by
        ext ⟨t,j⟩
        constructor
        · rintro ⟨v,hv,he⟩
          rw [← he]
          exact ⟨hv,rfl⟩
        rintro ⟨h₁,h₂⟩
        exact ⟨t,h₁,Prod.ext rfl h₂.symm⟩
      rw [ht]
      exact hS.prod (isOpen_discrete _)
    exact (hU.preimage hc.continuous).isOpenMap_subtype_val.comp (E.symm.isOpenMap.comp hj)
  obtain ⟨t,ht⟩ := common_point (fun i => L i ⁻¹' D) (fun i => ho.preimage (hl i)) (fun i => hd.preimage (he i))
  refine ⟨t.val,fun y hy => ?_⟩
  let a : p ⁻¹' U := ⟨y,show p y ∈ U from (mem_singleton_iff.mp hy).symm ▸ t.property⟩
  have hh : E a = (t,(E a).2) := Prod.ext (Subtype.ext ((hE a).trans hy)) rfl
  have ht' : (E.symm (t,(E a).2)).val ∈ D := ht _
  rwa [← hh,E.symm_apply_apply] at ht'

theorem CoverProjection.exists_omitted [IrreducibleSpace X] (F : M.CoverProjection d) (h : M.PlotAnalyticSet S)
    (hc : IsClosed (M.value ⁻¹' S)) (hn : S ≠ univ) :
    ∃ x, MvPolynomial.eval x F.p ≠ 0 ∧ x ∉ F.projection S := by
  have he : Dense (M.value ⁻¹' S)ᶜ := interior_eq_empty_iff_dense_compl.mp <|
    not_nonempty_iff_eq_empty.mp fun h' => hn (h.univ_of_interior hc h')
  obtain ⟨x,hx⟩ := F.nonempty
  have hu : IsOpen F.region := F.openU.preimage M.continuous_value
  obtain ⟨b,hb⟩ := missing_fiber F.cover (F.finite (F.proj ⟨M.point x,hx⟩))
    (he.preimage hu.isOpenMap_subtype_val) (hc.isOpen_compl.preimage continuous_subtype_val)
  refine ⟨b.val,b.property,?_⟩
  rintro ⟨y,hy,he⟩
  exact hb (Subtype.ext he) hy

end ZilberPink.Coordinates.ProjectiveModel
