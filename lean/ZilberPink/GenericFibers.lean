import ZilberPink.TupleOrbits
import ZilberPink.ProjectiveDensity
import ZilberPink.ZariskiDensity
import ZilberPink.SPRegular
import ZilberPink.ProjectiveCompact
import ZilberPink.ComplexTopology
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Testing an arithmetic family in its generic complex fiber

For a Zariski continuous map, specialization to a point
generic over the algebraic numbers preserves the existence
of a solution to an invariant locally closed condition.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter Topology
open scoped Topology

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m : ℕ}
  {M : ProjectiveModel X n} {N : ProjectiveModel T m}

theorem StableOverAlgebraics.exists_act_of_closure_eq (hM : M.StableOverAlgebraics)
    {x y : X} (he : M.arithmeticClosure {x} = M.arithmeticClosure {y}) :
    ∃ σ : ArithmeticAut, hM.act σ x = y := by
  obtain ⟨j,hx⟩ : ∃ j, M.rep x j ≠ 0 := by
    by_contra! h
    exact M.nonzero x (funext h)
  have hxy : y ∈ M.arithmeticClosure {x} := he.symm ▸ M.subset_arithmeticClosure _ (mem_singleton _)
  have hyx : x ∈ M.arithmeticClosure {y} := he ▸ M.subset_arithmeticClosure _ (mem_singleton _)
  have hy : M.rep y j ≠ 0 := by
    intro hn
    let U := {z | M.rep z j ≠ 0}
    have hd : Chow.DefinedOverAlgebraics M.chow Uᶜ := by
      apply (hM.definedOverAlgebraics_iff_invariant (M.isOpen_chartDomain j).isClosed_compl).mpr
      intro σ
      ext z
      constructor
      · rintro ⟨w,hw,rfl⟩ ht
        have hh := (hM.chart_act σ.symm ht).1
        rw [hM.act_symm,(hM.act σ).symm_apply_apply] at hh
        exact hw hh
      intro hz
      refine ⟨(hM.act σ).symm z,fun ht => ?_,(hM.act σ).apply_symm_apply z⟩
      have hh := (hM.chart_act σ ht).1
      rw [(hM.act σ).apply_symm_apply] at hh
      exact hz hh
    exact M.arithmeticClosure_minimal hd (singleton_subset_iff.mpr (fun ht => ht hn)) hyx hx
  obtain ⟨σ,hσ⟩ := Specialization.exists_arithmeticAut
    ((M.mem_arithmeticClosure_iff_chart hx hy).mp hxy) ((M.mem_arithmeticClosure_iff_chart hy hx).mp hyx)
  obtain ⟨hm,hc⟩ := hM.chart_act σ hx
  exact ⟨σ,M.eq_of_chart_eq hm hy (hc.trans hσ)⟩

variable (M)

theorem exists_avoiding_countable [LocallyCompactSpace M.Points] (Y : Subvariety X)
    {S : Set (Set X)} (hc : S.Countable) (h : ∀ D ∈ S, IsClosed D ∧ ¬ (Y : Set X) ⊆ D) :
    ∃ x ∈ (Y : Set X), x ∉ ⋃₀ S := by
  let A := M.value ⁻¹' (Y : Set X)
  haveI : LocallyCompactSpace A := (Y.isClosed.preimage M.continuous_value).locallyCompactSpace
  haveI : Countable S := hc.to_subtype
  obtain ⟨x,hx⟩ := Y.isIrreducible.1
  haveI : Nonempty A := ⟨⟨M.point x,hx⟩⟩
  let V := fun D : S => (M.value ∘ (Subtype.val : A → M.Points)) ⁻¹' D.valᶜ
  have ho (D : S) : IsOpen (V D) :=
    (h _ D.property).1.isOpen_compl.preimage (M.continuous_value.comp continuous_subtype_val)
  have hd (D : S) : Dense (V D) := by
    intro t
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    have he : Subtype.val '' V D = M.value ⁻¹' ((Y : Set X) \ D.val) := by
      ext w
      exact ⟨fun ⟨s,hs,he⟩ => he ▸ ⟨s.property,hs⟩,fun hw => ⟨⟨w,hw.1⟩,hw.2,rfl⟩⟩
    rw [he,M.closure_diff (h _ D.property).1 (h _ D.property).2]
    exact t.property
  obtain ⟨t,ht⟩ := (dense_iInter_of_isOpen ho hd).nonempty
  exact ⟨M.value t.val,t.property,fun ⟨D,hD,hw⟩ => mem_iInter.mp ht ⟨D,hD⟩ hw⟩

theorem exists_generic_image [LocallyCompactSpace M.Points] (Y : Subvariety X)
    {D : Set X} (hD : IsClosed D) (hn : ¬ (Y : Set X) ⊆ D)
    (N : ProjectiveModel T m) {f : X → T} (hf : Continuous f) :
    ∃ x ∈ (Y : Set X) \ D, N.arithmeticClosure {f x} = N.arithmeticClosure (f '' (Y : Set X)) := by
  let S := N.arithmeticExceptional (f '' (Y : Set X))
  obtain ⟨x,hx,hu⟩ := M.exists_avoiding_countable Y
    (((N.arithmeticExceptional_countable _).image (preimage f)).insert D)
    (show ∀ A ∈ insert D ((preimage f) '' S), IsClosed A ∧ ¬ (Y : Set X) ⊆ A from by
      rintro _ (rfl|⟨A,hA,rfl⟩)
      · exact ⟨hD,hn⟩
      exact ⟨(N.isClosed_of_described hA.1).preimage hf,fun he => hA.2 (image_subset_iff.mpr he)⟩)
  refine ⟨x,⟨hx,fun he => hu ⟨D,mem_insert _ _,he⟩⟩,N.arithmeticClosure_singleton_eq (mem_image_of_mem f hx) ?_⟩
  rintro ⟨A,hA,he⟩
  exact hu ⟨f ⁻¹' A,mem_insert_of_mem _ (mem_image_of_mem _ hA),he⟩

variable {M}

theorem StableOverAlgebraics.exists_solution_of_mem_closure (hM : M.StableOverAlgebraics)
    [LocallyCompactSpace M.Points] (hN : N.StableOverAlgebraics)
    {f : X → T} (hf : Continuous f) (he : ∀ σ x, f (hM.act σ x) = hN.act σ (f x))
    {S : Set X} (hs : IsLocallyClosed S) (hi : ∀ σ, MapsTo (hM.act σ) S S)
    {x : X} (hx : x ∈ closure S) (hg : MapsTo f S (N.arithmeticClosure {f x})) :
    ∃ y ∈ S, f y = f x := by
  haveI := M.noetherian
  obtain ⟨U,A,hU,hA,rfl⟩ := hs
  obtain ⟨B,hB,hc,hr,ha⟩ := TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hA
  let C := {Y ∈ B | ¬ Y ⊆ Uᶜ}
  have hm : U ∩ A ⊆ ⋃₀ C := by
    rintro y ⟨hy,hz⟩
    rw [ha] at hz
    obtain ⟨Z,hZ,hw⟩ := hz
    exact ⟨Z,⟨hZ,fun h => h hw hy⟩,hw⟩
  have hcl : IsClosed (⋃₀ C) := by
    rw [sUnion_eq_biUnion]
    exact (hB.subset (show C ⊆ B from fun _ h => h.1)).isClosed_biUnion fun _ h => hc _ h.1
  obtain ⟨Z,⟨hZ,hn⟩,hxZ⟩ := closure_minimal hm hcl hx
  let Y : Subvariety X := ⟨Z,hr _ hZ,hc _ hZ⟩
  obtain ⟨y,⟨hy,hy'⟩,hfy⟩ := M.exists_generic_image Y hU.isClosed_compl hn N hf
  have hyS : y ∈ U ∩ A := ⟨not_not.mp hy',ha.symm ▸ mem_sUnion_of_mem hy hZ⟩
  have eq : N.arithmeticClosure {f y} = N.arithmeticClosure {f x} := by
    refine Subset.antisymm (N.arithmeticClosure_minimal (hN.arithmeticClosure_defined _)
      (singleton_subset_iff.mpr (hg hyS))) ?_
    rw [hfy]
    exact N.arithmeticClosure_mono (singleton_subset_iff.mpr (mem_image_of_mem f hxZ))
  obtain ⟨σ,hσ⟩ := hN.exists_act_of_closure_eq eq
  exact ⟨hM.act σ y,hi σ hyS,(he _ _).trans hσ⟩

end ZilberPink.Coordinates.ProjectiveModel
