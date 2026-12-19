import ZilberPink.PointRealizationRelative
import ZilberPink.GenericFibers

/-!
# Detecting dominance from a nonmeagre set of points

The target has its classical topology in the hypothesis.
The conclusion concerns dominance for the Zariski topology.
-/

namespace ZilberPink.Coordinates

open Set Function

variable {A B : ModelObj} {r s t : ℕ}

theorem ModelObj.meagre_of_proper {C : Subvariety A.X} (h : C ≠ whole A.X) :
    IsMeagre (A.M.value ⁻¹' (C : Set A.X)) := by
  have hn : ¬ (whole A.X : Set A.X) ⊆ (C : Set A.X) :=
    fun he => h (le_antisymm (le_whole C) he)
  have hd := A.M.closure_diff C.isClosed hn
  have ht : Dense (A.M.value ⁻¹' (C : Set A.X))ᶜ := by
    apply dense_iff_closure_eq.mpr
    change closure (A.M.value ⁻¹' (univ \ (C : Set A.X))) = A.M.value ⁻¹' univ at hd
    simpa only [← compl_eq_univ_diff, preimage_compl, preimage_univ] using hd
  exact (isClosed_isNowhereDense_iff_compl.mpr
    ⟨(C.isClosed.preimage A.M.continuous_value).isOpen_compl,ht⟩).2.isMeagre

namespace Variation

variable {U : Variation B.M s} {J : Variation B.M t}
    {f : B.X → A.X} (hf : B.M.RegularInCharts A.M f)

/-- A pointwise orbit-rank equality over a nonmeagre set of
base points holds along a single dominant special variety. -/
theorem LocalHodgeRepresentation.exists_dominant_orbit_eq (h : J.LocalHodgeRepresentation U)
    (hn : ¬ IsMeagre (A.M.value ⁻¹' (f '' {x | J.pointOrbitRank x = U.pointOrbitRank x}))) :
    ∃ C ∈ J.data.special, J.data.a C = U.data.a C ∧ hf.imageClosure C = whole A.X := by
  let S := {C ∈ J.data.special | J.data.a C = U.data.a C}
  have hc : S.Countable := (J.countable_special_smooth B.smooth (J.closedTransported B.smooth)).mono
    (fun _ hx => hx.1)
  by_contra! hh
  apply hn
  have hm : IsMeagre (⋃ C ∈ S, A.M.value ⁻¹' (hf.imageClosure C : Set A.X)) :=
    isMeagre_biUnion hc (fun C hC => ModelObj.meagre_of_proper (hh C hC.1 hC.2))
  apply hm.mono
  rintro v ⟨x,hx,he⟩
  obtain ⟨C,hC,hx',he'⟩ := (h.orbit_eq_iff_special x).mp hx
  have hxv : A.M.value v ∈ closure (f '' (C : Set B.X)) := subset_closure ⟨x,hx',he⟩
  exact mem_iUnion₂.mpr ⟨C,⟨hC,he'⟩,hxv⟩

theorem openOrbitBound_of_pointwise {V : Variation A.M r}
    (hU : U.FiniteOptima) (hv : J.LocalHodgeRepresentation (V.pullback hf))
    (hu : J.LocalHodgeRepresentation U)
    (hn : ¬ IsMeagre (A.M.value ⁻¹' (f '' {x | J.pointOrbitRank x = U.pointOrbitRank x}))) :
    V.OpenOrbitBound := by
  obtain ⟨C,_,he,hd⟩ := hu.exists_dominant_orbit_eq hf hn
  exact openOrbitBound_of_correspondence hf hU hv hu he hd

end Variation
end ZilberPink.Coordinates
