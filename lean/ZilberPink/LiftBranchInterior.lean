import ZilberPink.LiftBranchBound
import ZilberPink.LiftBranchCorners
import ZilberPink.BranchPeriod
import ZilberPink.BranchThreshold
import ZilberPink.PeriodStabilizerCount

/-!
# Equations for count and Jacobian order in the interior of a chart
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

include hQ hI in
theorem zerosAt_count_source {t : Vec d} (ha : M.AnalyticSource f t) (c : ℕ) :
    ZerosAt {y | c ≤ V.periodStabilizerCount hΓ (f y)} t := by
  let q := fun y => t+y
  have hq : AnalyticAt ℂ q 0 := analyticAt_const.fun_add analyticAt_id
  have h₀ : q 0 = t := add_zero _
  have he : ZerosAt {y | c ≤ V.periodStabilizerCount hΓ (f (q y))} 0 :=
    V.analytic_periodStabilizerCount hΓ hQ hI c (ha q hq h₀)
  have h : AnalyticAt ℂ (fun v : Vec d => v-t) t := analyticAt_id.fun_sub analyticAt_const
  exact (he.preimage h (sub_self _)).congr (.of_forall fun _ => by simp [q])

include hf in
theorem zerosAt_box_order {t : Vec d} (ht : t ∈ box I) (c j : ℕ) :
    ZerosAt {y | threshold c (V.periodStabilizerCount hΓ (f y))
      (BranchOrder p j ((V.domainBranch hs hΓ hQ hI hD hm hp).val ∘ f) y)} t := by
  let W := V.domainBranch hs hΓ hQ hI hD hm hp
  obtain ⟨_,⟨L⟩⟩ := W.charts (W.val (f t))
  have hu := ((open_box I).eventually_mem ht).mono fun x hx => (W.branchAnalytic (hf x hx)).1
  have he := (W.branchAnalytic (hf t ht)).zerosAt_order (p := p) hu L L.mem j
  have hc (c) := V.zerosAt_count_source hΓ hQ hI (hf t ht) c
  exact (hc (c+1)).union ((hc c).inter he)

end
end ZilberPink.Coordinates.Variation
