import ZilberPink.LiftBranchFilled
import ZilberPink.LiftBranchPropagate

/-!
# Persistence of an irregular period along a resolved chart of equal periods

Only the first branch has a dense rank requirement. Its parameter
space is a polydisk with coordinate hyperplanes deleted.
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter JointCusp DomainQuotient DomainQuotient.BranchMap ArcResolution ComplexGerms
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r p d : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral)
    {D : Set (polarizedFrames V.weight V.label (V.Q z))} [LocallyCompactSpace (DomainQuotient Γ D)]
    (hD : LocallySaturated Γ D)
    (hm : ∀ t : M.Points, V.polarizedPeriodMap hΓ t ∈ PolarizedQuotient.mk Γ '' D)
    (hp : p = (V.data.p (whole X)).toNat)
    {f : Vec d → X} {I : Set (Fin d)} (hf : ∀ t ∈ box I, M.AnalyticSource f t)

open Resolution

include hf in
theorem badPairs_box {l e : ℕ} {A : Vec l → Vec d} {B : Vec l → Vec e}
    {g : Vec e → DomainQuotient Γ D} {Z : Set (DomainQuotient Γ D)}
    {F : Ultrafilter (Vec l)} (hF : (F : Filter (Vec l)) ≤ generic 0)
    (ha : AnalyticAt ℂ A 0) (ha₀ : A 0 = 0) (hu : ∀ᶠ t in 𝓝[toric l] 0, A t ∈ box I)
    (hb : AnalyticAt ℂ B 0)
    (he : ∀ᶠ t in 𝓝[toric l] 0, BranchAgreement Z p
      ((V.domainBranch hs hΓ hQ hI hD hm hp).val ∘ f) (A t) g (B t))
    (hi : ∀ᶠ t in 𝓝[toric l] 0, ZerosAt {v | ¬ Regular Z ((V.domainBranch hs hΓ hQ hI hD hm hp).val (f (A v))) p} t)
    (hw : ∀ᶠ t in (F : Filter (Vec l)), BadPair p
      ((V.domainBranch hs hΓ hQ hI hD hm hp).val ∘ f) (A t) g (B t)) :
    ∀ᶠ t in 𝓝[toric l] 0, ¬ Regular Z ((V.domainBranch hs hΓ hQ hI hD hm hp).val (f (A t))) p := by
  let W := V.domainBranch hs hΓ hQ hI hD hm hp
  let b := fun t => V.periodStabilizerCount hΓ (f (A t))
  refine badPairs_punctured hF W.charts ha hb he b ?_ ?_ hi hw
  · intro c j
    have hz := V.zerosAt_filled_box_order hs hΓ hQ hI hD hm hp hf c j
    refine ⟨_,(hz.preimage ha ha₀).constructible,?_⟩
    exact hu.mono fun t ht => or_iff_right (not_not.mpr ht.2)
  filter_upwards [hu,nhdsWithin_le_nhds ha.eventually_analyticAt] with t ht ha c j
  exact (V.zerosAt_box_order hs hΓ hQ hI hD hm hp hf ht c j).preimage ha rfl

end
end ZilberPink.Coordinates.Variation
