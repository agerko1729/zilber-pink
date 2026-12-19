import ZilberPink.DirichletCriterionMotion
import ZilberPink.DirichletCriterionShift
import ZilberPink.DirichletNormalization

/-!
# The reciprocal sign from smooth compact Dirichlet problems

The limit theorem needs only pointwise exhaustion at each
parameter in a common neighborhood. A truncation need not
have strictly positive energy.
-/

namespace ZilberPink.Energy.Dirichlet

open Set Filter Hermitian Cut MeasureTheory
open scoped Topology
noncomputable section

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    (X : ℂ → FlatCover F Ω) (ρ : F →* Mat r) (U : Set ℂ)

def MinimizingExhaustion : Prop :=
  ∃ (K : ∀ s, FlatMetric (X s) ρ) (D : ℕ → ℂ → Set ℂ), ∀ s ∈ U,
    IntegrableOn (K s).baseDensity (X s).base ∧ Exhausts (fun n => D n s) (X s).base ∧
      ∀ n, volume (frontier (D n s)) = 0 ∧ Nonempty (MinimizingMotion K (D n) s)

variable {X ρ U}

theorem MinimizingExhaustion.stationaryApprox (h : MinimizingExhaustion X ρ U)
    (hd : ∀ s ∈ U, RightDeck (X s)) (hp : ∀ s ∈ U, ∃ P : Finset ℂ, (X s).base = (P : Set ℂ)ᶜ) :
    StationaryApprox U (fun s => 16 * wholeEnergy (X s) ρ) := by
  obtain ⟨K,D,h⟩ := h
  refine ⟨fun n s => boundaryEnergy (K s) (D n s),?_,?_⟩
  · intro n s hs
    obtain ⟨_,he,hM⟩ := h s hs
    obtain ⟨hn,⟨M⟩⟩ := hM n
    exact ⟨boundary_nonneg _ (he.compact n),M.stationaryAt (hd s hs) (he.compact n) (he.inside n) hn⟩
  · intro s hs
    obtain ⟨P,hP⟩ := hp s hs
    obtain ⟨hi,he,hM⟩ := h s hs
    exact boundaryEnergy_tendsto hP hi he (fun n => (hM n).1)

theorem StationaryApprox.mono {V : Set ℂ} {e f : ℂ → ℝ} (h : StationaryApprox U e)
    (hv : V ⊆ U) (he : EqOn e f V) : StationaryApprox V f := by
  obtain ⟨E,hE,he'⟩ := h
  exact ⟨E,fun n z hz => hE n z (hv hz),fun z hz => he hz ▸ he' z (hv hz)⟩

end
end ZilberPink.Energy.Dirichlet

namespace ZilberPink.Energy.Characters

open Function Set Filter MeasureTheory Dirichlet
open scoped Topology

theorem sign_of_stationary_approx {Ω : Type*} [TopologicalSpace Ω] {A : PlaneAtlas Ω} {e : Ω → ℝ}
    (hr : A.Regular e) (hp : ∀ x, 0 < e x)
    (hs : ∀ x, ∃ U ∈ 𝓝 (A.proj x), StationaryApprox U (e ∘ (A.chart x).lift)) : ReciprocalSign A e := by
  intro i f hf hc ht hn
  refine sign_of_local_laplacian ?_ hf hc ht hn
  intro z hz
  let x := (A.chart i).lift z
  have hx : A.proj x = z := (A.chart i).proj z hz
  obtain ⟨U,hU,hS⟩ := hs x
  have hg := (A.chart x).agree (A.chart i) (A.mem x) ((A.chart i).mem hz)
  rw [hx] at hU hg
  obtain ⟨V,hv,ho,hz'⟩ := mem_nhds_iff.mp (inter_mem ((A.chart i).open_domain.mem_nhds hz) (inter_mem hU hg))
  have he : StationaryApprox V (e ∘ (A.chart i).lift) :=
    hS.mono (fun _ h => (hv h).2.1) (fun _ h => congrArg e (hv h).2.2)
  exact ⟨V,hz',ho,he.laplacian ho ((hr i).mono (fun _ h => (hv h).1))
    (hr.continuous.comp (A.chart i).cont).measurable (fun y _ => hp _)⟩

end ZilberPink.Energy.Characters
