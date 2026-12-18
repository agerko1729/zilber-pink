import ZilberPink.ChosenQuotient
import ZilberPink.ProjectiveAnalytic

/-!
# Pulling analytic tests back from a chosen flag quotient

Along a holomorphic plot, a single change of marking gives a
holomorphic frame representing the chosen period class at each
nearby point. Pull back local equations in that frame space, then
apply Chow on a smooth projective base. The test is prescribed.
No analytic structure or singular locus of the quotient is constructed.
-/

namespace ZilberPink.Coordinates.Variation

open ComplexGerms Filter Set
open scoped Topology Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n d r : ℕ}
  {M : ProjectiveModel X n} (V : Variation M r) {z : X} {Γ : Subgroup (RationalChange r)}
  (hΓ : V.monodromyGroup z ≤ Γ)

/-- A local holomorphic lift on each plot. The lifted frames lie in
the image formed using actual path transport. -/
theorem chosenPeriodMap_plot_lift {f : Vec d → X} (hf : M.Plot f) :
    ∃ B : Vec d → Mat r, AnalyticAt ℂ B 0 ∧
      ∀ᶠ t in 𝓝 0, ∃ ht : B t ∈ V.periodImage (whole X) z,
        V.chosenPeriodMap hΓ (f t) = flagClass V.label Γ ⟨B t, ht.1⟩ := by
  letI := M.pathConnected_points
  have hi := V.covers (f 0)
  obtain ⟨F, hF⟩ := V.transversality (f 0) d f hf (hf.eventually_of_near (V.openPatch _ _ hi))
  let η := PathConnectedSpace.somePath (M.point (f 0)) (M.point z)
  obtain ⟨e, he⟩ := V.plot_in_marked_fiber hf hi hF η
  let B := fun t => e.l * F t
  have ha : AnalyticAt ℂ B 0 := by
    change AnalyticAt ℂ (fun t i j => B t i j) 0
    exact analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr
      (analytic_mul_frame (A := fun _ => e.l) (fun _ _ => analyticAt_const) hF.analytic i)
  refine ⟨B, ha, ?_⟩
  filter_upwards [he] with t ht
  have hB : B t ∈ V.periodImage (whole X) z := ⟨ht.1, f t, mem_univ _, ht.2⟩
  refine ⟨hB, ?_⟩
  have hp := (V.periodMap_eq_periodClass_iff z (f t) ⟨B t, ht.1⟩).mpr ht.2
  exact congrArg (V.toFlagQuotient hΓ) hp

/-- Near every marked frame above the period image, membership
of its quotient class in `T` is given by finitely many holomorphic
equations. Their values away from the marked image are unrestricted. -/
def HasFrameEquations (z : X) (T : Set (FlagQuotient V.label Γ)) : Prop :=
  ∀ B ∈ V.periodImage (whole X) z, ∃ S : Set (Mat r), ZerosAt S B ∧
    ∀ᶠ C in 𝓝 B, ∀ hC : C ∈ V.periodImage (whole X) z,
      flagClass V.label Γ ⟨C, hC.1⟩ ∈ T ↔ C ∈ S

namespace HasFrameEquations

variable {V} {T : Set (FlagQuotient V.label Γ)}

/-- For example, one can take local coordinates of an analytic
quotient pulled back holomorphically to frames, and equations
in those coordinates. Only agreement on the marked image is used. -/
theorem of_local_coordinates
    (h : ∀ B ∈ V.periodImage (whole X) z, ∃ (m : ℕ) (q : Mat r → Vec m) (S : Set (Vec m)),
      AnalyticAt ℂ q B ∧ ZerosAt S (q B) ∧
      ∀ᶠ C in 𝓝 B, ∀ hC : C ∈ V.periodImage (whole X) z,
        flagClass V.label Γ ⟨C, hC.1⟩ ∈ T ↔ q C ∈ S) :
    V.HasFrameEquations z T := by
  intro B hB
  obtain ⟨_, q, S, hq, hs, he⟩ := h B hB
  exact ⟨q ⁻¹' S, hs.preimage hq rfl, he⟩

theorem plot_analytic (h : V.HasFrameEquations z T) (hΓ : V.monodromyGroup z ≤ Γ) :
    M.PlotAnalyticSet (V.chosenPeriodMap hΓ ⁻¹' T) := by
  intro k f hf
  obtain ⟨B, hB, he⟩ := V.chosenPeriodMap_plot_lift hΓ hf
  obtain ⟨h₀, _⟩ := he.self_of_nhds
  obtain ⟨S, hs, ht⟩ := h (B 0) h₀
  change ZerosAt (f ⁻¹' (V.chosenPeriodMap hΓ ⁻¹' T)) 0
  apply (hs.preimage hB rfl).congr
  filter_upwards [he, hB.continuousAt.tendsto.eventually ht] with t he ht
  obtain ⟨ht', hc⟩ := he
  change B t ∈ S ↔ V.chosenPeriodMap hΓ (f t) ∈ T
  rw [hc]
  exact (ht ht').symm

/-- Chow turns the holomorphic equations into Zariski closedness on
a projective base in smooth coordinates. -/
theorem isClosed_of_projective (h : V.HasFrameEquations z T) (hΓ : V.monodromyGroup z ≤ Γ)
    (hp : M.Projective) (hs : M.SmoothOfDim d) :
    IsClosed (V.chosenPeriodMap hΓ ⁻¹' T) :=
  ProjectiveModel.PlotAnalyticSet.isClosed_of_projective (h.plot_analytic hΓ) hp hs

end HasFrameEquations
end ZilberPink.Coordinates.Variation
