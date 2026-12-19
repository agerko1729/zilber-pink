import ZilberPink.JointDominanceOrbits
import ZilberPink.JointDominanceSum
import ZilberPink.JointDominanceBracket
import ZilberPink.JointDominanceLoops
import ZilberPink.MultisectionArithmetic

/-!
# Hodge realization for pairs of regular maps

If each map separately realizes the moving representations
whose original monodromy has finite image on its kernel,
then the paired map does so as well.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.RegularInCharts

open Function Variation EndHodge
noncomputable section

variable {A B C : ModelObj} {f : A.X → B.X} {g : A.X → C.X}
    (hf : A.M.RegularInCharts B.M f) (hg : A.M.RegularInCharts C.M g)

def HasHodgeLifts : Prop :=
  ∀ {r : ℕ} {V : Variation A.M r} {z : A.X} (D : V.MonodromySplit A.smooth z),
    V.FiniteKernelImage hf z → ∃ W : WeightedVariation B.M 0, (W.V.pullback hf).LoopInclusion D.moving.variation z

theorem hasHodgeLifts_of_denseRange (hd : DenseRange f) : hf.HasHodgeLifts :=
  fun D h => (D.finiteKernel_iff_hodge hf hd).mp h

variable {hf hg}

theorem HasHodgeLifts.segreMk (h₁ : hf.HasHodgeLifts) (h₂ : hg.HasHodgeLifts) :
    HasHodgeLifts (B := B.product C) (hf.segreMk hg) := by
  intro r V z M hm
  let K := (hg.loops z).ker
  let J := (hf.loops z).ker
  have hv : V.FiniteOn z (K ⊓ J) := by
    rw [inf_comm,← hf.ker_segreMk hg z]
    exact hm
  obtain ⟨s,E,he,⟨D⟩⟩ := V.exists_subgroupSubsystem z K
  have hle : E.space ≤ M.E.space := by
    rw [he,M.monodromy]
    exact fun _ hx => V.subgroupLie_le z K hx
  obtain ⟨t,F,_,hd,hu,⟨L⟩⟩ := D.exists_complement M.moving z (fun _ => rfl) hle
  have hh := hu.trans M.monodromy
  have hD := D.finiteOn_of_inter hv he
  have hL : L.variation.FiniteOn z K := by
    refine L.finiteOn_of_centralizes fun X hX Y hY => D.commutes_of_split L hh hd ?_ hY
    change pack X ∈ E.space
    rwa [he,mem_subspace,unpack_pack]
  obtain ⟨I⟩ := D.variation.exists_monodromySplit_smooth A.smooth z
  obtain ⟨P⟩ := L.variation.exists_monodromySplit_smooth A.smooth z
  obtain ⟨U,hU⟩ := h₁ I hD
  obtain ⟨W,hW⟩ := h₂ P hL
  have hi := hU.trans (D.loopInclusion_of_split L hh hd I)
  have hj := hW.trans (L.loopInclusion_of_split D ((sup_comm _ _).trans hh) hd.symm P)
  let R : WeightedVariation (B.product C).M 0 :=
    (WeightedVariation.pullback (B.M.regular_fst C.M) U).plus (WeightedVariation.pullback (B.M.regular_snd C.M) W)
  have ht : (R.V.pullback (hf.segreMk hg)).LoopInclusion (D.variation.directSum L.variation rfl) z :=
    hi.directSum hj (U.weight.trans W.weight.symm) rfl
  exact ⟨R,ht.trans (M.loopInclusion_sum D L hh)⟩

end
end ZilberPink.Coordinates.ProjectiveModel.RegularInCharts
