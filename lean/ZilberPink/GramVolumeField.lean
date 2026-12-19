import ZilberPink.GramVolumeGradient
import ZilberPink.GramFieldScalar

namespace ZilberPink.GramVolume

open Set Function Filter
open scoped Topology
noncomputable section

open MeasureTheory Energy.Hermitian GramField
open scoped ComplexOrder
variable {Ω G : Type} [TopologicalSpace Ω] [Group G]
    (C : FlatCover G Ω) {r : ℕ} {ρ : G →* Mat r} (H : FlatMetric C ρ)

theorem bounded_field (hi : IntegrableOn H.baseDensity C.base) {A : Mat r} (hA : A.PosSemidef) :
    Bounded C.proj (fun z => logdet (H.value z + A)) (8*Real.sqrt (r*H.total C.base)) := by
  intro B
  obtain ⟨P,hP⟩ := H.exists_chart B.chart
  let f := fun z => logdet (P.H z + A)
  let g := fun z => logdet (H.value (B.chart.lift z) + A)
  have he : f =ᵐ[B.disk.prob] g := B.disk.carried.mono fun z hz => congrArg (fun H => logdet (H+A)) (hP.values z hz)
  have h := dispersion P hA
  rw [hP.disk] at h
  refine ⟨h.1.congr he,?_⟩
  have hm : P.energy ≤ H.total C.base := by rw [hP.energy];exact H.total_mono hi B.base
  have hu : 8*Real.sqrt (r*P.energy) ≤ 8*Real.sqrt (r*H.total C.base) := by gcongr
  change B.disk.deviation g ≤ _
  unfold Energy.Disk.deviation
  rw [← integral_congr_ae he]
  refine (integral_congr_ae ?_).trans_le (h.2.trans hu)
  filter_upwards [he] with z hz
  rw [← hz]

/-- Uniform in the dimension and the auxiliary positive matrix. -/
theorem field_variation [PreconnectedSpace Ω] {x y : Ω} {V W : Set Ω} (hV : V ∈ 𝓝 x) (hW : W ∈ 𝓝 y) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (n : ℕ) (ρ : G →* Mat n) (H : FlatMetric C ρ),
      IntegrableOn H.baseDensity C.base → (∀ z ∈ V, H.value z = H.value x) → (∀ z ∈ W, H.value z = H.value y) →
        ∀ A : Mat n, A.PosSemidef →
          |logdet (H.value x+A)-logdet (H.value y+A)| ≤ L*Real.sqrt (n*H.total C.base) := by
  obtain ⟨L,hL,h⟩ := oscillation C.cover C.open_base hV hW
  refine ⟨L*8,by positivity,fun n ρ H hI hx hy A hA => ?_⟩
  rw [mul_assoc]
  exact h _ _ (bounded_field C H hI hA) (fun z hz => congrArg (fun H => logdet (H+A)) (hx z hz))
    (fun z hz => congrArg (fun H => logdet (H+A)) (hy z hz))

end
end ZilberPink.GramVolume
