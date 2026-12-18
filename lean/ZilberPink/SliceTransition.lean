import ZilberPink.ChosenQuotient
import ZilberPink.FlagSlice
import ZilberPink.ModelRegularGerm

/-!
# Changing the center of a flag slice

Two frames of the same chosen class give biholomorphic germs
in lowering coordinates for any saturated set of frames.
This compares the lifted germs. It does not identify singular
points of a quotient by a nontrivial stabilizer.
-/

namespace ZilberPink.Coordinates

open ComplexGerms Filter Set
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {a : Fin r → ℤ} {C D : Mat r} {Γ : Subgroup (RationalChange r)}

namespace LowerGauge

private theorem step_left (A B : Mat r) (p : ℤ) :
    step a (A * B) p = A.mulVec '' step a B p := columnSpace_mul _ _ _

private theorem reverse_step (e : RationalChange r) {B F : Mat r}
    (he : ∀ p, step a F p = step a (e.l * B) p) :
    ∀ p, step a B p = step a (e⁻¹.l * F) p := by
  intro p
  rw [step_left, he, ← step_left, ← mul_assoc, RationalChange.inv_l, e.vl, one_mul]

private def Transition (a : Fin r → ℤ) (e : RationalChange r) (C D : Mat r)
    (f : Mat r → Mat r) : Prop :=
  AnalyticAt ℂ f 1 ∧ f 1 = 1 ∧ ∀ᶠ R in 𝓝 1,
    (f R).det ≠ 0 ∧ (∀ i j, a j ≤ a i → f R i j = (1 : Mat r) i j) ∧
    ∀ p, step a (D * f R) p = step a (e.l * (C * R)) p

private theorem exists_transition (e : RationalChange r) (hC : C.det ≠ 0) (hD : D.det ≠ 0)
    (he : ∀ p, step a D p = step a (e.l * C) p) :
    ∃ f, Transition a e C D f := by
  let L := e.l * C
  have hL : IsUnit L.det := by
    rw [show L = e.l * C from rfl, Matrix.det_mul]
    exact (Matrix.isUnit_det_of_left_inverse e.vl).mul (isUnit_iff_ne_zero.mpr hC)
  let F := fun R : Mat r => L * R * L⁻¹ * D
  have hF : AnalyticAt ℂ F 1 := by
    let T := (LinearMap.mulRight ℂ D).comp ((LinearMap.mulRight ℂ L⁻¹).comp (LinearMap.mulLeft ℂ L))
    exact (LinearMap.toContinuousLinearMap T).analyticAt 1
  have hF₀ : F 1 = D := by simp only [F, mul_one, L.mul_nonsing_inv hL, one_mul]
  let f := sliceCoordinates a D ∘ F
  have hf : AnalyticAt ℂ f 1 := (analytic_sliceCoordinates a hD).comp_of_eq hF hF₀
  have hf₀ : f 1 = 1 := by simp only [f, Function.comp_apply, hF₀, sliceCoordinates_self a hD]
  refine ⟨f, hf, hf₀, ?_⟩
  have ht : Tendsto F (𝓝 1) (𝓝 D) := by simpa only [hF₀] using hF.continuousAt.tendsto
  filter_upwards [ht.eventually (eventually_sliceCoordinates a hD)] with R hR
  refine ⟨hR.1, hR.2.1, fun p => (hR.2.2 p).trans ?_⟩
  change step a ((L * R * L⁻¹) * D) p = step a (e.l * (C * R)) p
  rw [step_left, he, ← step_left, show e.l * C = L from rfl, mul_assoc, L.nonsing_inv_mul hL,
    mul_one, ← mul_assoc]

private theorem Transition.maps {e : RationalChange r} {f g : Mat r → Mat r}
    (hf : Transition a e C D f) (hg : Transition a e⁻¹ D C g)
    (he : e ∈ Γ) (hC : C.det ≠ 0) (hD : D.det ≠ 0) {S : Set (Mat r)}
    (hS : ∀ B F, flagClass a Γ B = flagClass a Γ F → B.val ∈ S → F.val ∈ S) :
    ∀ᶠ R in 𝓝 1, R ∈ flagSlice a S C → f R ∈ flagSlice a S D ∧ g (f R) = R := by
  have ht : Tendsto f (𝓝 1) (𝓝 1) := by simpa only [hf.2.1] using hf.1.continuousAt.tendsto
  filter_upwards [hf.2.2, ht.eventually hg.2.2] with R hfr hgr hR
  have hr : (C * R).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hC hR.1
  have hd : (D * f R).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hD hfr.1
  have hh : flagClass a Γ ⟨C * R, hr⟩ = flagClass a Γ ⟨D * f R, hd⟩ := by
    apply (flagClass_eq_iff _ _ _ _).mpr
    exact ⟨e, he, fun p => (hfr.2.2 p).trans (step_left _ _ _)⟩
  refine ⟨⟨hfr.1, hfr.2.1, hS _ _ hh hR.2.2⟩, ?_⟩
  exact eq_of_lower_step_eq hC hgr.1 hR.1 hgr.2.1 hR.2.1
    (fun p => (hgr.2.2 p).trans (reverse_step e hfr.2.2 p).symm)

/-- The slice germ of a saturated set is independent of the
invertible central frame representing a given quotient class. -/
theorem biholomorphicAt_flagSlice {S : Set (Mat r)}
    (hS : ∀ B F, flagClass a Γ B = flagClass a Γ F → B.val ∈ S → F.val ∈ S)
    (hC : C.det ≠ 0) (hD : D.det ≠ 0)
    (h : flagClass a Γ ⟨C, hC⟩ = flagClass a Γ ⟨D, hD⟩) :
    BiholomorphicAt (flagSlice a S C) 1 (flagSlice a S D) 1 := by
  obtain ⟨e, he, hh⟩ := (flagClass_eq_iff _ _ _ _).mp h
  have he' : ∀ p, step a D p = step a (e.l * C) p := fun p => (hh p).trans (step_left _ _ _).symm
  obtain ⟨f, hf⟩ := exists_transition e hC hD he'
  obtain ⟨g, hg⟩ := exists_transition e⁻¹ hD hC (reverse_step e he')
  exact ⟨f, g, hf.1, hg.1, hf.2.1, hg.2.1, hf.maps hg he hC hD hS,
    hg.maps (by rwa [inv_inv]) (Γ.inv_mem he) hD hC hS⟩

end LowerGauge

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ}
  {M : ProjectiveModel X n} (V : Variation M r) {z : X} (hΓ : V.monodromyGroup z ≤ Γ)

theorem biholomorphicAt_flagSlice (Z : Subvariety X) (hC : C.det ≠ 0) (hD : D.det ≠ 0)
    (h : flagClass V.label Γ ⟨C, hC⟩ = flagClass V.label Γ ⟨D, hD⟩) :
    BiholomorphicAt (flagSlice V.label (V.chosenImage hΓ Z) C) 1
      (flagSlice V.label (V.chosenImage hΓ Z) D) 1 := by
  refine LowerGauge.biholomorphicAt_flagSlice ?_ hC hD h
  rintro B F he ⟨B', hb, heq⟩
  have hB : B' = B := Subtype.ext heq
  subst B'
  exact ⟨F, (show flagClass V.label Γ F ∈ V.chosenPeriodMap hΓ '' (Z : Set X) from he ▸ hb), rfl⟩

end Variation
end ZilberPink.Coordinates
