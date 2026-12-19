import ZilberPink.LiftBranchInterior
import ZilberPink.LiftBranchSource
import ZilberPink.BranchEquations
import ZilberPink.CuspSymmetryZeros

/-!
# Filling the order threshold over omitted coordinate hyperplanes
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

include hf in
theorem zerosAt_filled_box_order (c j : ℕ) :
    ZerosAt {y | y ∉ corners I ∨ threshold c (V.periodStabilizerCount hΓ (f y))
      (BranchOrder p j ((V.domainBranch hs hΓ hQ hI hD hm hp).val ∘ f) y)} 0 := by
  let W := V.domainBranch hs hΓ hQ hI hD hm hp
  rcases I.eq_empty_or_nonempty with h|h
  · have he (t : Vec d) : t ∈ corners I := by simp [corners,h]
    refine (V.zerosAt_box_order hs hΓ hQ hI hD hm hp hf ⟨Metric.mem_ball_self zero_lt_one,he 0⟩ c j).congr ?_
    exact .of_forall fun t => (or_iff_right (not_not.mpr (he t))).symm
  obtain ⟨k,l,b,a,hk,hb,ha,hb₀,ha₀,hba,hab,he,hu⟩ := exists_split_box h
  obtain ⟨P⟩ := V.exists_powerCusp (f := f ∘ b) hk
    (fun t h₁ h₂ => ProjectiveModel.AnalyticSource.comp (hf _ (hu _ h₁ h₂)) (hb t))
  letI := M.pathConnected_points
  let η := PathConnectedSpace.somePath (M.point P.center) (M.point z)
  have hP : P.SelectionEquations η Γ := by
    intro c T hT
    have h : P.localGroup η Γ ≤ PeriodSymmetry.isometries (V.Q P.center) := P.local_isometry η hQ
    have h' := P.symmetry_zeros hk h (P.local_integral η hI) (test := T) hT
    simpa only [PowerCusp.Select,PowerCusp.Matches,CuspSymmetry.Good,PeriodSymmetry.Fixes,CuspSymmetry.untwist,and_assoc] using h'
  have hsrc : ∀ᶠ y in 𝓝 0, divisor y ≠ 0 → M.AnalyticSource (f ∘ b) y := by
    have ht : Tendsto b (𝓝 0) (𝓝 0) := by simpa only [hb₀] using (hb 0).continuousAt.tendsto
    filter_upwards [ht.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with y hy hd
    exact ProjectiveModel.AnalyticSource.comp (hf _ ⟨hy,(he y).mpr hd⟩) (hb y)
  have ht := P.filled_threshold hΓ η hs hQ hI hD hm hp hP hsrc c j
  refine (ht.preimage (ha 0) ha₀).congr ?_
  filter_upwards [Metric.ball_mem_nhds _ zero_lt_one] with y hy
  change divisor (a y) = 0 ∨ threshold c (V.periodStabilizerCount hΓ (f (b (a y))))
    (W.SourceOrder j (f ∘ b) (a y)) ↔ y ∉ corners I ∨ _
  have he' := he (a y)
  rw [hba] at he'
  by_cases hi : y ∈ corners I
  · have han : BranchAnalytic (W.val ∘ f) (b (a y)) := by rw [hba]; exact W.branchAnalytic (hf _ ⟨hy,hi⟩)
    have hv := W.sourceOrder_iff_branchOrder (g := f ∘ b) (hb (a y)) han .rfl
      ⟨a,ha _,hab _,Eventually.of_forall hba⟩ j
    rw [hv,hba,or_iff_right (he'.mp hi),or_iff_right (not_not.mpr hi)]
  exact iff_of_true (.inl (not_ne_iff.mp (mt he'.mpr hi))) (.inl hi)

end
end ZilberPink.Coordinates.Variation
