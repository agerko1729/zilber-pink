import ZilberPink.BKUReturnOpen
import ZilberPink.RealDomainAction
import ZilberPink.FlagSlice

/-! Local surjectivity onto the flags of a regular one-dimensional orbit. -/

namespace ZilberPink.Coordinates

open Set Filter LowerGauge ComplexGerms
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r d : ℕ} {a : Fin r → ℤ} {B : Mat r} {G : Set (Mat r)}
    {F : Vec d → Mat r} {U : Set (Vec d)}

theorem orbitFlags_filled
    (hr : RegularAt (flagSlice a (orbitFrames a G B) (F 0)) 1 1) (hf : AnalyticAt ℂ F 0)
    (hs : ∀ᶠ t in 𝓝 0, F t ∈ orbitFrames a G B) (hn : ∃ᶠ t in 𝓝 0, ¬ ∀ p, step a (F t) p = step a (F 0) p)
    (hU : U ∈ 𝓝 0) :
    ∀ᶠ A in 𝓝 (F 0), A ∈ orbitFrames a G B → ∃ t ∈ U, ∀ p, step a A p = step a (F t) p := by
  let C := F 0
  have hd : C.det ≠ 0 := hs.self_of_nhds.1
  let v := sliceCoordinates a C
  let q := v ∘ F
  let T := flagSlice a (orbitFrames a G B) C
  have hv : AnalyticAt ℂ v C := analytic_sliceCoordinates a hd
  have hv₀ : v C = 1 := sliceCoordinates_self a hd
  have ha : ∀ᶠ A in 𝓝 C, A ∈ orbitFrames a G B → v A ∈ T ∧ ∀ p, step a (C * v A) p = step a A p := by
    filter_upwards [eventually_sliceCoordinates a hd] with A h hA
    have hq : (C * v A).det ≠ 0 := by rw [Matrix.det_mul];exact mul_ne_zero hd h.1
    exact ⟨⟨h.1,h.2.1,mem_orbitFrames_of_step_eq hq h.2.2 hA⟩,h.2.2⟩
  have hm : ∀ᶠ t in 𝓝 0, q t ∈ T ∧ ∀ p, step a (C * q t) p = step a (F t) p :=
    hs.mp (hf.continuousAt.eventually ha)
  have hn' : ∃ᶠ t in 𝓝 0, q t ≠ 1 := by
    refine (hn.and_eventually hm).mono ?_
    rintro t ⟨ht,_,he⟩ hh
    rw [hh,mul_one] at he
    exact ht fun p => (he p).symm
  have ho : map q (𝓝 0) = 𝓝[T] 1 := hr.one_fills (hv.comp_of_eq hf rfl) hv₀ (hm.mono fun _ h => h.1) hn'
  let D := {t ∈ U | ∀ p, step a (C * q t) p = step a (F t) p}
  have hD : q '' D ∈ 𝓝[T] 1 := by
    rw [←ho]
    exact image_mem_map (inter_mem hU (hm.mono fun _ h => h.2))
  have hj : ∀ᶠ A in 𝓝 C, v A ∈ T → v A ∈ q '' D := by
    have ht : Tendsto v (𝓝 C) (𝓝 1) := by rw [←hv₀];exact hv.continuousAt
    exact ht.eventually (eventually_nhdsWithin_iff.mp hD)
  filter_upwards [ha,hj] with A hA hq h
  obtain ⟨hT,he⟩ := hA h
  obtain ⟨t,⟨ht,hg⟩,heq⟩ := hq hT
  rw [heq] at hg
  exact ⟨t,ht,fun p => (he p).symm.trans (hg p)⟩

end
end ZilberPink.Coordinates
