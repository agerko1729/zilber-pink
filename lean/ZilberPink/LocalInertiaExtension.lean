import ZilberPink.LocalInertiaProper

/-!
# Extension of the lattice and the filtration on the open of limit periods

Torsion-free global monodromy makes the local monodromy trivial
on the finite local monodromy locus. The variation then extends
there in the original integral markings.
-/

namespace ZilberPink.Coordinates

open Set

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {U B : Set X} {ho : IsOpen U}

theorem ProjectiveModel.regular_inclusionOpen (M : ProjectiveModel X n) (ho : IsOpen U) (hb : IsOpen B) (h : U ⊆ B) :
    (M.restrictOpen ho).RegularInCharts (M.restrictOpen hb) (Set.inclusion h) :=
  (show (M.restrictOpen ho).SameCoordinates (M.restrictOpen hb) (Set.inclusion h) from
    fun y => ⟨1,one_ne_zero,(one_smul ℂ (M.rep y.val)).symm⟩).regular

namespace Variation

variable [IrreducibleSpace X] [IrreducibleSpace U] (V : Variation (M.restrictOpen ho) r) (ht : M.Smooth)
    (z : U) (hfree : ∀ e ∈ V.monodromyGroup z, IsOfFinOrder e → e = 1)

include ht hfree in
omit [IrreducibleSpace U] in
theorem extends_on_finiteMonodromy (hb : IsOpen B) (hu : U ⊆ B) (h : ∀ x ∈ B, V.FiniteMonodromyAt x) :
    ∃ W : Variation (M.restrictOpen hb) r, W.pullback (M.regular_inclusionOpen ho hb hu) = V := by
  let P := (Subtype.val : B → X) ⁻¹' U
  have hp : IsOpen P := ho.preimage continuous_subtype_val
  let f := fun y : P => (⟨y.val.val,y.property⟩ : U)
  let g := fun y : U => (⟨Set.inclusion hu y,y.property⟩ : P)
  letI : Nonempty B := ⟨Set.inclusion hu z⟩
  letI : Nonempty P := ⟨g z⟩
  letI : IrreducibleSpace B := hb.isOpenEmbedding_subtypeVal.irreducibleSpace
  letI : IrreducibleSpace P := hp.isOpenEmbedding_subtypeVal.irreducibleSpace
  let N := M.restrictOpen hb
  have hf : (N.restrictOpen hp).RegularInCharts (M.restrictOpen ho) f :=
    (show (N.restrictOpen hp).SameCoordinates (M.restrictOpen ho) f from
      fun y => ⟨1,one_ne_zero,(one_smul ℂ (M.rep y.val.val)).symm⟩).regular
  have hg : (M.restrictOpen ho).RegularInCharts (N.restrictOpen hp) g :=
    (show (M.restrictOpen ho).SameCoordinates (N.restrictOpen hp) g from
      fun y => ⟨1,one_ne_zero,(one_smul ℂ (M.rep y.val)).symm⟩).regular
  have hh : (V.pullback hf).TorsionLocalMonodromy := by
    intro x _
    obtain ⟨W,hW,hx⟩ := (h x.val x.property).torsion
    refine ⟨Subtype.val ⁻¹' W,(M.sameCoordinates_restrictOpen hb).regular.preimage_near hW,fun y γ hγ => ?_⟩
    rw [V.pullback_transportChange hf γ]
    exact hx (f y) (hf.onPath γ) hγ
  have hm := hh.trivial (g z) (fun _ he => hfree _ (V.pullback_monodromyGroup_le hf (g z) he))
  have hs := M.smooth_restrictOpen hb ht
  refine ⟨hm.extension hs,?_⟩
  exact congrArg (fun L : Variation (N.restrictOpen hp) r => L.pullback hg) (hm.restrict_extension hs)

include ht hfree in
theorem extends_on_period_domain (hk : M.ClassicallyCompact) (hb : M.CoordinateBoundary U) :
    let B := {x | V.FiniteMonodromyAt x}
    ∃ (hB : IsOpen B) (h : U ⊆ B) (W : Variation (M.restrictOpen hB) r),
      W.pullback (M.regular_inclusionOpen ho hB h) = V := by
  intro B
  have hs := M.smooth_restrictOpen ho ht
  obtain ⟨E,he,ho',_,_⟩ := V.exists_proper_extension_finiteMonodromy hs le_rfl (V.monodromy_domainLevel hs z) ht hk hb
  have hu : U ⊆ B := fun x hx => he.subset (show M.point x ∈ E.B from E.subset hx)
  rw [he] at ho'
  exact ⟨ho',hu,V.extends_on_finiteMonodromy ht z hfree ho' hu (fun _ hx => hx)⟩

end Variation
end ZilberPink.Coordinates
