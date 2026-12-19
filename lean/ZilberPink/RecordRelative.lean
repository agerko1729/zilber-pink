import ZilberPink.RecordVisible
import ZilberPink.RecordEmbedded

/-!
# One rational-base point estimate excludes a dense set in the complex input
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace AffinePrincipal.Incidence

open PrimeChart MvPolynomial
variable {d n : ℕ}

namespace Recording

variable {q : RatPol d} {hq : q ≠ 0} {Y : Subvariety (openObj q hq).X}
  (R : Recording (rationalMap d q) (rationalMap_ne hq) Y)

variable (K : R.amplifiers) (W : WeightedVariation (openObj q hq).M 1)

theorem finite_visible (h : RationalPointTest) :
    (W.V.maximalDropsIn Y ∩ R.visible K).Finite := by
  refine ((R.finite_points K W h).image (R.projection K)).subset ?_
  rintro x ⟨hx,hv⟩
  obtain ⟨y,hy,he⟩ := R.exists_fixed K hx.1 hv
  refine ⟨y,R.optimal_enlarged K W hy ?_,he⟩
  rw [he]
  exact W.V.maximalDropsIn_optimal hx

include K in
theorem not_dense (h : RationalPointTest) : ¬ (Y : Set (openObj q hq).X) ⊆ closure (W.V.maximalDropsIn Y) := by
  let U := R.visible K
  let F := W.V.maximalDropsIn Y ∩ U
  have hf : F.Finite := R.finite_visible K W h
  have ho : IsOpen U := R.open_visible K
  have hn : ¬ (Y : Set (openObj q hq).X) ⊆ F := by
    intro hg
    have he : (W.V.maximalDropsIn Y).Finite := hf.subset (fun _ hx => hg hx.1)
    exact W.V.not_dense_of_finite_maximalDropsIn Y he (hg.trans (inter_subset_left.trans subset_closure))
  obtain ⟨x,hx,hu,hF⟩ := Y.isIrreducible.2 _ _ ho hf.isClosed.isOpen_compl
    ⟨R.sample,R.good.choose_spec.1,R.sample_mem K⟩ (not_subset.mp hn)
  intro hd
  obtain ⟨y,⟨hy,hn'⟩,hY⟩ := mem_closure_iff.mp (hd hx) _ (ho.inter hf.isClosed.isOpen_compl) ⟨hu,hF⟩
  exact hn' ⟨hY,hy⟩

end Recording

end AffinePrincipal.Incidence
end
end ZilberPink.Coordinates
