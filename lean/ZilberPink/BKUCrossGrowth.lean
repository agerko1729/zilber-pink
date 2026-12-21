import ZilberPink.BKUCrossCuts
import ZilberPink.CodimensionTestFiber

/-!
# Finitely many relative maxima with all line images retained

For each subvariety take the intersection of all pair cuts
containing it. If every strict enlargement would increase the
joint orbit dimension, the subvariety is a component of this
intersection inside the input.
-/

namespace ZilberPink.Coordinates.LineProduct

open Set WeightedVariation CodimensionTest
noncomputable section
variable {B : ModelObj} {w : ℤ} (L : List (Axis B w)) (Y : Subvariety B.X)

def maxima : Set (Subvariety B.X) :=
  {Z | Z ≤ Y ∧ Retains L Z Y ∧ OrbitGrowth (A := B) (sum (systems L)).V Z Y}

variable {L Y}

theorem FinitePairs.maxima_finite (hf : FinitePairs L Y) : (maxima L Y).Finite := by
  letI := B.M.noetherian
  have hc (S : Set (Set B.X)) (hs : S ⊆ cuts L) :
      (maximalMembers (inside ((Y : Set B.X) ∩ ⋂₀ S))).Finite :=
    finite_maximalMembers_inside (Y.isClosed.inter (isClosed_sInter (fun _ h => cuts_closed L (hs h))))
  apply ((cuts_finite L).powerset.biUnion hc).subset
  rintro Z ⟨hle, hr, hg⟩
  let S := {D ∈ cuts L | (Z : Set B.X) ⊆ D}
  refine mem_iUnion₂.mpr ⟨S, fun _ hd => hd.1, subset_inter hle (subset_sInter (fun _ hd => hd.2)), ?_⟩
  intro T ht hlt
  have hy : T ≤ Y := ht.trans inter_subset_left
  obtain ⟨D, hd, hzD, htD⟩ := hf.separate hlt.le hy hr (hg T hy hlt)
  exact htD ((ht.trans inter_subset_right).trans (sInter_subset_of_mem (show D ∈ S from ⟨hd, hzD⟩)))

variable {s : ℕ} {U : Variation B.M s}

/-- The same bound on the number of candidates applies to
every system locally represented by the joint variation. -/
theorem FinitePairs.represented_maxima_finite (hf : FinitePairs L Y)
    (h : (sum (systems L)).V.LocalHodgeRepresentation U) :
    {Z | Z ≤ Y ∧ Retains L Z Y ∧ OrbitGrowth (A := B) U Z Y}.Finite := by
  apply hf.maxima_finite.subset
  rintro Z ⟨hle, hr, hg⟩
  refine ⟨hle, hr, fun T ht hlt => ?_⟩
  have hi := h.increment B.smooth hlt.le
  have hd := hg T ht hlt
  omega

theorem FinitePairs.special_finite (hf : FinitePairs L Y) :
    {Z ∈ (sum (systems L)).V.pathSpecial | Z ≤ Y ∧ Retains L Z Y}.Finite := by
  rw [(sum (systems L)).V.pathSpecial_eq_smooth B.smooth]
  exact hf.maxima_finite.subset fun _ hz =>
    ⟨hz.2.1, hz.2.2, fun _ _ hlt => (sum (systems L)).V.domain_lt_of_special_smooth B.smooth hz.1 hlt⟩

theorem FinitePairs.optima_finite (hf : FinitePairs L Y) :
    {Z ∈ optima (sum (systems L)).V.data.e (inside (Y : Set B.X)) | Retains L Z Y}.Finite :=
  hf.maxima_finite.subset (fun _ hz => ⟨hz.1.1, hz.2, orbit_growth_source (A := B) hz.1 Subset.rfl⟩)

theorem FinitePairs.represented_optima_finite (hf : FinitePairs L Y)
    (h : (sum (systems L)).V.LocalHodgeRepresentation U) :
    {Z ∈ optima U.data.e (inside (Y : Set B.X)) | Retains L Z Y}.Finite :=
  (hf.represented_maxima_finite h).subset
    (fun _ hz => ⟨hz.1.1, hz.2, orbit_growth_source (A := B) hz.1 Subset.rfl⟩)

theorem FinitePairs.period_optima_finite (hf : FinitePairs L Y) :
    {Z ∈ optima (sum (systems L)).V.data.δ (inside (Y : Set B.X)) | Retains L Z Y}.Finite :=
  hf.optima_finite.subset (fun _ hz => ⟨period_optima_subset (A := B) _ _ hz.1, hz.2⟩)

end
end ZilberPink.Coordinates.LineProduct
