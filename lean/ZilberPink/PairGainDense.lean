import ZilberPink.PairGainIndependent
import ZilberPink.ZariskiSamplesTest

/-!
# Controlling joint increments by pairs in a dense subset

Partition the points by the ideal they induce in the
derived algebra of an auxiliary list. There are finitely
many parts. On each part, adding a point after one other
point gives at most the increment after the entire list.
-/

namespace ZilberPink.Coordinates.JointGrowth

open Set WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w)

def sharedIdeal (L : List B.X) (y : B.X) :=
  PairGain.restriction (samples W L) (W.freeze y) (Classical.arbitrary B.X)

theorem finite_sharedIdeals (L : List B.X) : (range (sharedIdeal W L)).Finite :=
  (PairGain.finite_range_restriction (samples W L) (Classical.arbitrary B.X)).subset
    (by rintro _ ⟨x,rfl⟩;exact ⟨W.freeze x,rfl⟩)

theorem gain_frozen (L : List B.X) (x y : B.X) :
    gain W L y = Filtered.rank (parabolicSpace W.V.label (W.V.H y y)) ((samples W L).axis (W.freeze y) x) := by
  rw [gain,size_eq _ _ x,size_eq _ _ x]
  exact (samples W L).V.directSum_point_increment (W.freeze y).V ((samples W L).weight.trans (W.freeze y).weight.symm) x

theorem pair_le_of_shared {L : List B.X} {y z : B.X} (he : sharedIdeal W L y ≤ sharedIdeal W L z) :
    gain W [y] z ≤ gain W L z := by
  let x := Classical.arbitrary B.X
  have h := PairGain.axis_rank_le (samples W L) (W.freeze y) (W.freeze z) x he
  have hq : (samples W [y]).V.LocalHodgeQuotient (W.freeze y).V :=
    (samples W []).V.directSum_quotient_right (W.freeze y).V ((samples W []).weight.trans (W.freeze y).weight.symm)
  rw [gain_frozen W [y] x,gain_frozen W L x]
  exact (Filtered.rank_mono _ (axis_anti (W.freeze z) hq x)).trans h

theorem dense_same_value {Y : Subvariety B.X} {S : Set B.X} (hs : (Y : Set B.X) ⊆ closure S)
    {T : Type} (f : B.X → T) (hf : (range f).Finite) :
    ∃ U ⊆ S, (Y : Set B.X) ⊆ closure U ∧ ∀ x ∈ U, ∀ y ∈ U, f x = f y := by
  letI := hf.to_subtype
  let D := fun i : range f => {x ∈ S | f x = i.val}
  have h : (Y : Set B.X) ⊆ ⋃ i, closure (D i) := by
    apply hs.trans (closure_minimal _ (isClosed_iUnion_of_finite (fun _ => isClosed_closure)))
    intro x hx
    exact mem_iUnion.mpr ⟨⟨f x,mem_range_self _⟩,subset_closure ⟨hx,rfl⟩⟩
  obtain ⟨i,hi⟩ := Cover.one_member Y.isIrreducible _ (fun _ => isClosed_closure) (fun x hx => mem_iUnion.mp (h hx))
  exact ⟨D i,fun _ hu => hu.1,hi,fun _ hx _ hy => hx.2.trans hy.2.symm⟩

theorem dense_pair_bound {Y : Subvariety B.X} {S : Set B.X} (hs : (Y : Set B.X) ⊆ closure S) :
    ∃ T ⊆ S, (Y : Set B.X) ⊆ closure T ∧ ∀ x ∈ T, ∀ y ∈ T, gain W [x] y ≤ slope W S := by
  obtain ⟨L,hL⟩ := slope_attained W S (nonempty_of_dense hs)
  obtain ⟨T,hT,hd,he⟩ := dense_same_value hs _ (finite_sharedIdeals W L)
  exact ⟨T,hT,hd,fun x hx y hy => (pair_le_of_shared W (he x hx y hy).le).trans
    ((gain_le_width W S L (hT hy)).trans_eq hL)⟩

end
end ZilberPink.Coordinates.JointGrowth
