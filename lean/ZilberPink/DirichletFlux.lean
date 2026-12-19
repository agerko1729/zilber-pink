import ZilberPink.DirichletVariation
import ZilberPink.YGVariation

/-!
# From stationary compact truncations to global flux

At each parameter a new centered spatial coordinate and
truncation may be used. No derivative bound uniform in
the truncation index is required.
-/

namespace ZilberPink.Energy.Dirichlet

open Filter Set MeasureTheory
open scoped Topology ContDiff

def StationaryAt (e : ℂ → ℝ) (t : ℂ) : Prop :=
  ∃ (r : ℕ) (K : Set ℂ) (P : Family r K t), e =ᶠ[𝓝 t] P.energy

variable {e f : ℂ → ℝ} {t : ℂ}

theorem StationaryAt.congr (h : StationaryAt e t) (he : f =ᶠ[𝓝 t] e) : StationaryAt f t := by
  obtain ⟨r,K,P,h⟩ := h
  exact ⟨r,K,P,he.trans h⟩

theorem StationaryAt.smooth (h : StationaryAt e t) : ContDiffAt ℝ ∞ e t := by
  obtain ⟨r,K,P,he⟩ := h
  exact P.energy_smooth.at.congr_of_eventuallyEq he

theorem StationaryAt.variation_inequality (h : StationaryAt e t) (hp : 0 < e t) :
    2 * (Weak.partialDeriv 1 e t ^ 2 + Weak.partialDeriv Complex.I e t ^ 2) ≤ e t * Weak.lap e t := by
  obtain ⟨r,K,P,he⟩ := h
  have hv (v : ℂ) : Weak.partialDeriv v e =ᶠ[𝓝 t] Weak.partialDeriv v P.energy :=
    (eventually_eventually_nhds.mpr he).mono fun _ hy => congrArg (fun L : ℂ →L[ℝ] ℝ => L v) (show e =ᶠ[𝓝 _] P.energy from hy).fderiv_eq
  have hs (v : ℂ) : Weak.partialDeriv v (Weak.partialDeriv v e) t =
      Weak.partialDeriv v (Weak.partialDeriv v P.energy) t := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) (hv v).fderiv_eq
  simp only [(hv _).eq_of_nhds,he.eq_of_nhds,Weak.lap,hs]
  exact P.variation_inequality (he.eq_of_nhds ▸ hp)

theorem StationaryAt.lap_reciprocal (h : StationaryAt e t) (hp : 0 < e t) :
    0 ≤ Weak.lap (Weak.reciprocal ∘ e) t :=
  Weak.lap_reciprocal_nonnegative (h.smooth.of_le (show (2 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)) hp (h.variation_inequality hp)

def StationaryLimit (U : Set ℂ) (e : ℂ → ℝ) : Prop :=
  ∃ E : ℕ → ℂ → ℝ, (∀ n z, z ∈ U → 0 < E n z ∧ StationaryAt (E n) z) ∧
    (∀ z ∈ U, Tendsto (fun n => E n z) atTop (𝓝 (e z)))

theorem StationaryLimit.variation {U : Set ℂ} (h : StationaryLimit U e) (hu : IsOpen U) :
    ∃ E : ℕ → ℂ → ℝ, (∀ n, Measurable (E n)) ∧
      (∀ n z, z ∈ U → 0 < E n z ∧ ContDiffAt ℝ 2 (E n) z ∧
        2 * (Weak.partialDeriv 1 (E n) z ^ 2 + Weak.partialDeriv Complex.I (E n) z ^ 2) ≤
          E n z * Weak.lap (E n) z) ∧ (∀ z ∈ U, Tendsto (fun n => E n z) atTop (𝓝 (e z))) := by
  classical
  obtain ⟨E,hE,ht⟩ := h
  let G := fun n => U.indicator (E n)
  refine ⟨G,?_,?_,?_⟩
  · intro n
    have hc : ContinuousOn (E n) U := fun z hz => (hE n z hz).2.smooth.continuousAt.continuousWithinAt
    exact hc.measurable_piecewise continuousOn_const hu.measurableSet
  · intro n z hz
    have heq : G n =ᶠ[𝓝 z] E n := mem_of_superset (hu.mem_nhds hz) fun _ hy => indicator_of_mem hy _
    have hs := (hE n z hz).2.congr heq
    have hpos := heq.eq_of_nhds.symm ▸ (hE n z hz).1
    exact ⟨hpos,hs.smooth.of_le (show (2 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top),hs.variation_inequality hpos⟩
  intro z hz
  exact (ht z hz).congr' (Eventually.of_forall fun _ => (indicator_of_mem hz _).symm)

theorem StationaryLimit.laplacian {U : Set ℂ} (h : StationaryLimit U e) (hu : IsOpen U)
    (he : LocallyLipschitzOn U e) (hm : Measurable e) (hp : ∀ z ∈ U, 0 < e z) :
    ∃ m, Weak.Laplacian U (Weak.reciprocal ∘ e) m := by
  obtain ⟨E,hE,hv,ht⟩ := h.variation hu
  obtain ⟨m,hh,_⟩ := Weak.flux_of_variation_limit hu he hm hp hE (fun n z hz => (hv n z hz).1)
    (fun n z hz => (hv n z hz).2.1) (fun n z hz => (hv n z hz).2.2) ht
  exact ⟨m,hh⟩

end ZilberPink.Energy.Dirichlet

namespace ZilberPink.Energy.PlaneAtlas

open Filter Set MeasureTheory
open scoped Topology

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  {A : PlaneAtlas Ω} {e : Ω → ℝ}

theorem exists_flux_of_stationary_limit (he : A.Regular e) (hp : ∀ x, 0 < e x)
    (h : ∀ i, Dirichlet.StationaryLimit (A.chart i).domain (e ∘ (A.chart i).lift)) :
    ∃ ν, A.WeakFlux e ν :=
  exists_flux_of_variation_limit he hp fun i => (h i).variation (A.chart i).open_domain

end ZilberPink.Energy.PlaneAtlas
