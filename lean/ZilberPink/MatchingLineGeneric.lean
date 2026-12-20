import ZilberPink.MatchingLineAvoidance
import ZilberPink.SmoothOrbit

/-!
# A generic point detecting failure of the arithmetic matching test

If arithmetic matching fails in the sense of Baire category,
every classical open set contains a maximal point through
which the test fails on every smooth regular restriction.
-/

namespace ZilberPink.Coordinates

open Function Set
noncomputable section

variable {A B : ModelObj}

private theorem meagre_closed {D : Set A.X} (hd : IsClosed D) {x : A.X} (hx : x ∉ D) :
    IsMeagre (A.M.value ⁻¹' D) := by
  have h := A.M.closure_diff (Y := whole A.X) hd (fun he => hx (he (mem_univ x)))
  have ht : Dense (A.M.value ⁻¹' D)ᶜ := by
    apply dense_iff_closure_eq.mpr
    change closure (A.M.value ⁻¹' (univ \ D)) = A.M.value ⁻¹' univ at h
    simpa only [← compl_eq_univ_diff,preimage_compl,preimage_univ] using h
  exact (isClosed_isNowhereDense_iff_compl.mpr
    ⟨(hd.preimage A.M.continuous_value).isOpen_compl,ht⟩).2.isMeagre

namespace WeightedVariation

variable (V : WeightedVariation A.M 0)

theorem exists_bad_mark (h : IsMeagre (A.M.value ⁻¹' V.arithmeticFullMatches))
    {U : Set A.M.Points} (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ x, A.M.point x ∈ U ∧ V.V.pointOrbitRank x = V.V.data.a (whole A.X) ∧
      ∀ (B : ModelObj) (f : B.X → A.X) (hf : B.M.RegularInCharts A.M f), x ∈ range f →
        IsMeagre (B.M.value ⁻¹' (pullback hf V).arithmeticFullMatches) := by
  obtain ⟨S,hc,hs,he⟩ := V.arithmetic_matches_avoidance h
  let T := V.V.data.special \ {whole A.X}
  have ht : T.Countable := (V.V.countable_special_smooth A.smooth (V.V.closedTransported A.smooth)).mono diff_subset
  have hh : whole A.X ∉ S ∪ T := fun hy => hy.elim hs (fun hv => hv.2 rfl)
  have hm := ModelObj.meagre_locus (hc.union ht) hh
  letI := A.M.locallyCompactSpace_points
  obtain ⟨z,hz,hz'⟩ := not_subset.mp (fun hu => not_isMeagre_of_isOpen ho hn (hm.mono hu))
  let x := A.M.value z
  have hx {Y : Subvariety A.X} (hy : Y ∈ S ∪ T) : x ∉ (Y : Set A.X) :=
    fun hx => hz' (mem_iUnion₂.mpr ⟨Y,hy,hx⟩)
  refine ⟨x,hz,?_,?_⟩
  · letI := A.M.t1
    obtain ⟨Y,hY,hp,hg⟩ := V.V.exists_special_above A.smooth.1 (point x)
    have hw : Y = whole A.X := by
      by_contra hy
      exact hx (Or.inr ⟨hY,hy⟩) (hp rfl)
    subst Y
    exact (V.V.domain_point x).symm.trans (V.V.domain_eq_smooth A.smooth hp hg.symm)
  rintro B f hf ⟨u,hu⟩
  have hb : IsMeagre (⋃ Y ∈ S, B.M.value ⁻¹' (f ⁻¹' (Y : Set A.X))) := by
    apply isMeagre_biUnion hc
    intro Y hY
    apply meagre_closed (Y.isClosed.preimage hf.continuous) (x := u)
    change f u ∉ (Y : Set A.X)
    rw [hu]
    exact hx (Or.inl hY)
  apply hb.mono
  intro y hy
  obtain ⟨Y,hY,h'⟩ := mem_iUnion₂.mp (he (show f (B.M.value y) ∈ V.arithmeticFullMatches from hy))
  exact mem_iUnion₂.mpr ⟨Y,hY,h'⟩

end WeightedVariation
end
end ZilberPink.Coordinates
