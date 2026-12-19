import ZilberPink.WeilEnergyArea
import ZilberPink.WeilEnergyLine
import ZilberPink.WeilHarmonicTension
import ZilberPink.DirichletHarmonicWhole

/-!
# The Weil metric realizes the planar energy infimum

Every sheet is a horizontal disk locally. Zero tension gives
Dirichlet minimality on compact truncations. The exhaustion
theorem then applies to the integrable Weil density.
-/

namespace ZilberPink.Coordinates.Variation

open Matrix Energy Hermitian PathCover Filter Set Function
open scoped Matrix.Norms.Frobenius Topology ComplexOrder

noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {x : X}

variable {G Ω : Type} [Group G] [TopologicalSpace Ω] {Z : FlatCover G Ω}
    (A : WeilMarking Z M x)

theorem harmonic_weilMetric (L : Sheet Z) {t : ℂ} (ht : t ∈ L.region) :
    Dirichlet.MetricGerm ((V.weilMetric A).value ∘ L.lift) t ∧
      Dirichlet.tension ((V.weilMetric A).value ∘ L.lift) t = 0 := by
  have hh : ∀ᶠ z in 𝓝 t, PuncturedLine.HorizontalAt V.weight V.label (V.Q x)
      (V.weilFrame ∘ A.lift ∘ L.lift) z := by
    filter_upwards [L.open_region.mem_nhds ht] with z hz
    have he : id =ᶠ[𝓝 z] Z.z ∘ L.lift := (L.open_region.eventually_mem hz).mono fun _ hy => (L.proj _ hy).symm
    exact V.horizontal_weilLift A L.lift z (L.cont.continuousAt (L.open_region.mem_nhds hz)) (analyticAt_id.congr he)
  exact ⟨WeilHarmonic.germ hh,WeilHarmonic.tension_zero hh⟩

theorem wholeEnergy_eq_weilMetric [Nonempty Ω] {P : Finset ℂ} (hP : Z.base = (P : Set ℂ)ᶜ) :
    Cut.wholeEnergy Z (V.weilMatrices A) = (V.weilMetric A).total Z.base / 16 := by
  obtain ⟨_,_,h⟩ := exists_weilMetric_area_bound r
  exact Dirichlet.wholeEnergy_eq_of_harmonic hP _ (h V A P hP).1
    (fun L _ ht => (V.harmonic_weilMetric A L ht).1) (fun L _ ht => (V.harmonic_weilMetric A L ht).2)

end
end ZilberPink.Coordinates.Variation

namespace ZilberPink.Coordinates.AffineLine

open PathCover Energy.Hermitian MeasureTheory

theorem wholeEnergy_eq_weil {P : Finset ℂ} {r : ℕ} (V : Variation (model P) r) (w : punctured P) :
    wholeEnergy V w = (∫ z in punctured P, (weilMetric V w).baseDensity z) / 16 := by
  letI : Nonempty (Total w) := ⟨PathCover.point w⟩
  exact V.wholeEnergy_eq_weilMetric (weilMarking w) (P := P) rfl

theorem wholeEnergy_mem {P : Finset ℂ} {r : ℕ} (V : Variation (model P) r) (w : punctured P) :
    wholeEnergy V w ∈ Energy.Cut.wholeValues (puncturedCover P w) (V.loopMatrices (classicalLine P) w) := by
  obtain ⟨_,_,h⟩ := Variation.exists_weilMetric_area_bound r
  rw [wholeEnergy_eq_weil]
  exact ⟨weilMetric V w,(h V (weilMarking w) P rfl).1,rfl⟩

end ZilberPink.Coordinates.AffineLine
