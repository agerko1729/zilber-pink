import ZilberPink.FlagDegreeOrdinary
import ZilberPink.FlagDegreeEnd
import ZilberPink.FlagDegreeTuple

/-!
# Uniform bounds on all filtration minors in a split frame
-/

namespace ZilberPink.Coordinates

open Matrix Filter HodgeMinors PlaneVariation Plucker PlaneFlag
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

def PlaneVariation.flagBound (r m : ℕ) : ℕ := (m+1)*((FlagDegree.width r m+1)*(3*r)+1)

namespace FlagDegree

variable {X : Type} [TopologicalSpace X] {n r k : ℕ} {M : ProjectiveModel X n} {P : Finset ℂ}
    {f : ℂ → X} {V : Variation M r} {hf : Curve M P f} {B : PolMat r}
    {p : ℤ} {e : Rows r k}

theorem tests (D : (V.planeAtlas hf).Splitting) (h : Matches D.frame B)
    (he : Select V.label p e) :
    Tests P ((width r P.card+1)*(3*k)) (minor B e) (metric D.frame B e) := by
  refine ⟨fun _ hz => h.positive he hz,?_,fun _ hz i => h.ordinary he hz i,?_,fun i => end_order D h he i none⟩
  · intro z
    obtain ⟨s,hs⟩ := Function.ne_iff.mp (he.wedge_ne (h.basis z))
    exact ⟨s,(eval_minor B e s z).trans_ne hs⟩
  intro z hz i
  obtain ⟨C,hC⟩ := end_order D h he i (some ⟨z,hz⟩)
  have ht : Tendsto (fun t : ℂ => t-z) (𝓝[≠] z) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hu : ContinuousAt (fun t : ℂ => t-z) z := continuousAt_id.sub continuousAt_const
      simpa only [sub_self] using hu.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] z ≤ 𝓝 z)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact sub_ne_zero.mpr ht
  refine ⟨C,?_⟩
  filter_upwards [ht.eventually hC] with t ht
  simpa only [Pole.back,add_sub_cancel] using ht

theorem minor_bound (D : (V.planeAtlas hf).Splitting) (h : Matches D.frame B)
    (he : Select V.label p e) (s : Rows r k) : (minor B e s).natDegree ≤ flagBound r P.card := by
  have hk : k ≤ r := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ he.injective
  refine ((tests D h he).degree s).trans ?_
  unfold flagBound
  gcongr

end FlagDegree
end
end ZilberPink.Coordinates
