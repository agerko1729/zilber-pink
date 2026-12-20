import ZilberPink.PunctureRigidityDistinct
import ZilberPink.PunctureAlignConclusion

/-!
# Arithmeticity with repeated sites under local return alignment
-/

namespace ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered

open Function Set Filter Coordinates PlaneVariation LogDegree Matrix
open PathCover PlaneFlag FrameTuple FreeCoordinates BoundaryFamily RealizedFamily GaugeFamily ArithmeticKernel
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r h l : ℕ} {d : Fin r → ℤ} {W : Slots d l → Ring h}
    {v : Vec h → Fin l → ℂ} {y : Vec (h+r*r)} {P : Finset ℂ} {x : ℂ}

namespace DistinctSites

theorem adjustable_congr {m : ℕ} {A : Slots d m → Ring h} {u : Vec h → Vec m}
    (he : coeff A (base h r y) = coeff W (base h r y))
    (hp : ∀ σ : ArithmeticAut, punctures u (σ ∘ base h r y) = punctures v (σ ∘ base h r y))
    (ha : Adjustable A u x y) : Adjustable W v x y := by
  intro U hU
  filter_upwards [ha U hU] with w hw hσ
  obtain ⟨t,ht,hb,hi⟩ := hw hσ
  refine ⟨t,ht,hb,?_⟩
  obtain ⟨σ,rfl⟩ := hσ
  change base h r t = σ ∘ base h r y at hb
  unfold IntegralAt at hi ⊢
  rw [hb,coeff_act] at hi ⊢
  rwa [hp,he] at hi

variable {V : Variation (AffineLine.model P) r} {z : punctured P}

theorem adjustable_of_motion (hp : punctures v (base h r y) = P)
    (hs : scalarPart (basis W (base h r y)) = polePolynomial P)
    (hn : NormalSplit P (coeff W (base h r y)) d)
    (hV : ∃ R : Realization V (coeff W (base h r y)), ConjugateReturn.initial z R = FrameTuple.matrix h r y)
    (hv : ∀ σ : ArithmeticAut, v (σ ∘ base h r y) = σ ∘ v (base h r y))
    (hu : ContinuousAt (v ∘ base h r) y) (hm : MotionAligns V z) :
    Adjustable W v z.val y := by
  obtain ⟨π,hb⟩ := exists_based hp hs hn hV
  let u := fun y => v y ∘ π
  have he (σ : ArithmeticAut) : u (σ ∘ base h r y) = σ ∘ u (base h r y) := by
    unfold u
    rw [hv,Function.comp_assoc]
  have ht (σ : ArithmeticAut) : punctures u (σ ∘ base h r y) = P.image σ := by
    rw [punctures,he,← Finset.image_image]
    exact congrArg (Finset.image σ) hb.poles
  have hh (σ : ArithmeticAut) : punctures u (σ ∘ base h r y) = punctures v (σ ∘ base h r y) := by
    rw [ht,punctures,hv,← Finset.image_image]
    exact congrArg (Finset.image σ) hp.symm
  have hc : ContinuousAt (u ∘ base h r) y :=
    continuousAt_pi.mpr (fun i => continuousAt_pi.mp hu (π i))
  obtain ⟨S,hS,hg⟩ := exists_generating_loops P z
  obtain ⟨k,⟨C⟩⟩ := Specialization.exists_chart y
  exact adjustable_congr (coeff_resize hs hn) hh
    (hb.adjustable_of_chart hS hg ht hc (hb.chart_aligned (C:=C) he hc hm hS))

end DistinctSites

variable {b q : ℕ} {p : Vec (size d l b q+r*r)} {V : Variation (AffineLine.model P) r} {z : punctured P}

/-- The number of pole slots can exceed the cardinality of the deleted set. -/
theorem MotionAligns.algebraic (hm : MotionAligns V z)
    (hi : IsolatedData (primary d l b q) (polesOf d l b q) z.val p)
    (hp : punctures (polesOf d l b q) (base _ _ p) = P)
    (hs : scalarPart (basis (primary d l b q) (base _ _ p)) = polePolynomial P)
    (hn : NormalSplit P (coeff (primary d l b q) (base _ _ p)) d)
    (R : Realization V (coeff (primary d l b q) (base _ _ p)))
    (hR : ConjugateReturn.initial z R = FrameTuple.matrix _ _ p) :
    ∀ i, IsAlgebraic ℚ (base (size d l b q) r p i) := by
  have hu : ContinuousAt (polesOf d l b q ∘ base (size d l b q) r) p :=
    (continuous_pi fun _ => continuous_apply _).continuousAt
  exact hi.algebraic_of_conjugates (DistinctSites.adjustable_of_motion hp hs hn ⟨R,hR⟩ (fun _ => rfl) hu hm)

end
end ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered
