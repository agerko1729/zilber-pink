import ZilberPink.ACPCriterion

/-!
# Optima on every closed input from one auxiliary curve

A nonmaximal optimum drops the orbit dimension by at least
two. Its special closure is numerical in period dimension
one. Inside an input it must be a component of the
intersection with this special closure.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
    (hp : V.data.p (whole X) = 1)

include hs hp

theorem finiteOptima_of_finite_numerical_one (h : FiniteLocus V.data.numerical) : V.FiniteOptima := by
  letI := M.noetherian
  have ht := h.1
  rw [V.maximal_numerical_period_one hs hp] at ht
  intro A hA
  apply ((finite_maximalMembers_inside hA).union
    (ht.biUnion fun Z _ => finite_maximalMembers_inside (hA.inter Z.isClosed))).subset
  intro Z hZ
  obtain ⟨Y,hY,hle⟩ := exists_maximal_inside hA hZ.1
  rcases hle.eq_or_lt with rfl | hlt
  · exact Or.inl hY
  have hd := hZ.2 Y hY.1 hlt
  change V.data.a Z - sdim Z < V.data.a Y - sdim Y at hd
  have hi := sdim_strictMono hs.1 hlt
  have ha := V.domain_mono (le_whole Y)
  obtain ⟨W,hW,hZW,hg⟩ := V.exists_special_above hs.1 Z
  have he := V.domain_eq_smooth hs hZW hg.symm
  have hn : W ∈ V.data.numerical := by
    refine ⟨hW,?_⟩
    have hh : 0 ≤ V.data.p W := Int.natCast_nonneg _
    change V.data.a W - V.data.p W < V.data.a (whole X) - V.data.p (whole X)
    omega
  right
  refine mem_iUnion₂.mpr ⟨W,hn,subset_inter hZ.1 hZW,?_⟩
  intro U hU hZU
  have hUW : U ≤ W := fun _ hx => (hU hx).2
  have hu := hZ.2 U (fun _ hx => (hU hx).1) hZU
  change V.data.a Z - sdim Z < V.data.a U - sdim U at hu
  have ht := V.domain_mono hUW
  have hi := sdim_strictMono hs.1 hZU
  omega

theorem finiteOptima_iff_curve_one (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)
    (A : M.SurjectiveCurve) :
    V.FiniteOptima ↔ (optima (V.pullback A.regular).data.e univ).Finite := by
  refine ⟨fun h => (V.finite_exceptional_preimage_iff hs A hp.le).mp (V.finite_exceptional_preimage hs A hp.le h),
    fun h => V.finiteOptima_of_finite_numerical_one hs hp ?_⟩
  have ht := (V.finite_numerical_iff_curve_one hs hΓ hl hp A).mpr h
  rwa [V.chosenImageNumerical_eq,V.imageNumerical_eq_smooth hs] at ht

theorem finiteOptima_iff_numerical_one (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ) :
    V.FiniteOptima ↔ FiniteLocus (V.chosenImageNumerical hΓ) := by
  obtain ⟨A⟩ := M.exists_surjective_curve hs
  exact (V.finiteOptima_iff_curve_one hs hp hΓ hl A).trans (V.finite_numerical_iff_curve_one hs hΓ hl hp A).symm

end ZilberPink.Coordinates.Variation
