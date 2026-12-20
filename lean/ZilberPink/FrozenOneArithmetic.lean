import ZilberPink.FrozenOneOptima
import ZilberPink.RationalSweepWhole
import ZilberPink.ABYDimension
import ZilberPink.ProjectiveDensity

/-!
# Single arithmetic samples for a fixed part

Arithmetic competitors are tested with the same defect and
arbitrary closed ambient constraints. An arithmetic optimum
has at least one arithmetic point to choose from.
-/

namespace ZilberPink.Coordinates

open Set CMSweep
noncomputable section
variable {A B : ModelObj} {r s : ℕ} {V : Variation B.M r} {U : Variation B.M s}

namespace CMSweep.ArithmeticCompetitors

theorem representation (h : ArithmeticCompetitors V) (he : V.LocalHodgeRepresentation U) :
    ArithmeticCompetitors U :=
  fun T hT => (h T hT).subset (he.optima_subset B.smooth _)

theorem pullback {f : A.X → B.X} (h : ArithmeticCompetitors V) (hf : A.M.RegularInCharts B.M f)
    (ha : A.M.StableOverAlgebraics) (hb : B.M.StableOverAlgebraics)
    (he : ∀ σ x, f (ha.act σ x) = hb.act σ (f x)) : ArithmeticCompetitors (V.pullback hf) := by
  apply (arithmeticCompetitors_iff ha _).mpr
  intro Y hY
  obtain ⟨D,hD,hd,hsub⟩ := (arithmeticCompetitors_iff hb V).mp h _ (hf.imageClosure_defined ha hb he hY)
  obtain ⟨E,hE,hn,hdim⟩ := hf.generic_relative_dim Y
  let F := f ⁻¹' D
  have hF : IsClosed F := hD.preimage hf.continuous
  have hne : ¬ (Y : Set A.X) ⊆ F := fun ht => hd.not_ge (closure_minimal (image_subset_iff.mpr ht) hD)
  have hproper : (Y : Set A.X) ∩ (E ∪ F) ⊂ (Y : Set A.X) := by
    refine lt_of_le_of_ne inter_subset_left fun hh => ?_
    exact (isPreirreducible_iff_isClosed_union_isClosed.mp Y.isIrreducible.2 E F hE hF
      (hh.ge.trans inter_subset_right)).elim hn hne
  refine ⟨_,Y.isClosed.inter (hE.union hF),hproper,fun Z hz hZ ht x hx => ⟨hz hx,?_⟩⟩
  by_cases hv : (Z : Set A.X) ⊆ E
  · exact Or.inl (hv hx)
  have hr := hdim Z hz hv
  have hg : V.data.e (hf.imageClosure Z) < V.data.e (hf.imageClosure Y) := by
    simp only [Variation.source_defect_sdim] at ht ⊢
    rw [(V.pullback_ranks hf B.smooth Z).2,(V.pullback_ranks hf B.smooth Y).2] at ht
    omega
  exact Or.inr (hsub _ (closure_mono (image_mono hz)) (hf.imageClosure_defined ha hb he hZ)
    hg (subset_closure ⟨x,hx,rfl⟩))

end CMSweep.ArithmeticCompetitors

namespace FrozenOne

variable {w : ℤ} (W C : WeightedVariation B.M w)

theorem arithmeticCompetitors (hb : B.M.StableOverAlgebraics) (hp : C.V.data.p (whole B.X) = 0)
    (h : ∀ x, B.M.AlgebraicPoint x → ArithmeticCompetitors (W.V.frozenPair x)) :
    ArithmeticCompetitors (W.plus C).V := by
  obtain ⟨F,hF,hfin,hcover⟩ := exists_finite_samples W C hp {x | B.M.AlgebraicPoint x}
  intro T hT
  apply (hfin.biUnion (fun x hx => h x (hF hx) T hT)).subset
  intro Y hY
  have hm : ((Y : Set B.X) ∩ {x | B.M.AlgebraicPoint x}).Nonempty := by
    by_contra hn
    have hd := hb.closure_algebraicPoints hY.1.2
    change closure ((Y : Set B.X) ∩ {x | B.M.AlgebraicPoint x}) = (Y : Set B.X) at hd
    rw [not_nonempty_iff_eq_empty.mp hn,closure_empty] at hd
    exact Y.isIrreducible.1.ne_empty hd.symm
  obtain ⟨u,hu,hy⟩ := hcover _ Y hY hm
  exact mem_iUnion₂.mpr ⟨u,hu,hy⟩

end FrozenOne
end
end ZilberPink.Coordinates
