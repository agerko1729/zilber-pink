import ZilberPink.DirichletDistancePair
import ZilberPink.DirichletBochnerBound
import ZilberPink.DirichletDistanceUniform
import ZilberPink.DirichletDistanceRound

/-!
# Uniform estimates for harmonic extensions of varying Dirichlet data

The representations may vary with the parameter. Smoothness
of the reference metrics is tested in local flat frames.
No continuity of the solutions in the parameter is required.
-/

/-!
## Tension and gradient bounds for a compact family of reference metrics
-/

namespace ZilberPink.Energy.Dirichlet.TraceDistance

open Filter Set Matrix Hermitian
open scoped Topology ComplexOrder Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {H K : ℂ → Mat r} {z : ℂ}

def cost (H : ℂ → Mat r) (z : ℂ) :=
  Hermitian.density H z + pair (H z) (H z) (tension H z) (tension H z)

theorem cost_eq (h : MetricGerm H z) :
    cost H z = (area H hol z + trPair (tension H z) (tension H z)).re := by
  have hd := dual_cov_speed h (bar hol) hol
  rw [bar_bar,torsion h hol (bar hol)] at hd
  have he : (H z)⁻¹ * (tension H z)ᴴ * H z = tension H z := (hd.eq h.unit).symm
  rw [cost,pair,he,Complex.add_re,area_eq_density h]
  rfl

theorem cost_change (h : MetricGerm H z) (k : MetricGerm K z) {T : Mat r}
    (ht : IsUnit T.det) (he : K =ᶠ[𝓝 z] change Tᴴ T H) : cost K z = cost H z := by
  have hu : IsUnit Tᴴ.det := by simpa [det_conjTranspose] using ht
  rw [cost_eq h,cost_eq k,area,area,current,current,tension,tension,
    speed_change h.smooth hu he hol,speed_change h.smooth hu he (bar hol),
    cov_change h hu ht he,trPair_change ht,trPair_change ht]

theorem continuous_cost {H : Point → Mat r} {s : ℂ} (h : MetricGerm H (s,z)) :
    ContinuousAt (fun p : Point => cost (fun x => H (p.1,x)) p.2) (s,z) := by
  let A := cov H (bar Z) (speed H Z)
  have hA : Smooth A (s,z) := h.cov _ (h.speed _)
  have hc := Complex.continuous_re.continuousAt.comp ((h.area Z).add (hA.current hA)).at.continuousAt
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [h.near] with p hp
  obtain ⟨t,x⟩ := p
  change cost (fun y => H (t,y)) x = (area H Z (t,x) + trPair (A (t,x)) (A (t,x))).re
  simp only [cost_eq hp.spa,A,tension_slice hp]
  simp only [area,current,Z,bar_spa,speed_slice hp]

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {X : FlatCover F Ω}
    {P S : Set ℂ} (ρ : ℂ → F →* Mat r) (V : ℂ → Ω → Mat r)

theorem cost_bounded [Nonempty Ω] (hc : IsCompact P) (hs : IsCompact S) (hu : S ⊆ X.base)
    (hv : ∀ t ∈ P, ∀ a p, V t (X.deck a p) = (ρ t a)ᴴ * V t p * ρ t a)
    (hm : ∀ t ∈ P, ∀ (L : Sheet X) z, z ∈ S → z ∈ L.region →
      MetricGerm (fun p : Point => V p.1 (L.lift p.2)) (t,z)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ P, ∀ (L : Sheet X) z, z ∈ S → z ∈ L.region → cost (V t ∘ L.lift) z ≤ C := by
  obtain ⟨T,hT⟩ := exists_center_sheets X
  let f := fun p : Point => cost (V p.1 ∘ (T p.2).lift) p.2
  have he (t : ℂ) (ht : t ∈ P) (L : Sheet X) (z : ℂ) (hz : z ∈ S) (hl : z ∈ L.region) :
      f (t,z) = cost (V t ∘ L.lift) z := by
    have h := hT z (hu hz)
    obtain ⟨a,ha⟩ := change_sheet hl h
    apply cost_change (hm t ht L z hz hl).spa (hm t ht (T z) z hz h).spa (unit_rep (ρ t) a)
    filter_upwards [ha] with y hy
    change V t ((T z).lift y) = (ρ t a)ᴴ * V t (L.lift y) * ρ t a
    rw [hy,Function.comp_apply,hv t ht]
  have hh : ContinuousOn f (P ×ˢ S) := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    have hl := hT z (hu hz)
    have h := continuous_cost (hm t ht (T z) z hz hl)
    refine h.continuousWithinAt.congr_of_eventuallyEq ?_ rfl
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds
      ((continuousAt_snd : ContinuousAt Prod.snd (t,z)).eventually ((T z).open_region.eventually_mem hl))]
      with p hp hL
    exact he p.1 hp.1 (T z) p.2 hp.2 hL
  obtain ⟨b,hb⟩ := (hc.prod hs).bddAbove_image hh
  refine ⟨max b 0,le_max_right _ _,fun t ht L z hz hl => ?_⟩
  rw [← he t ht L z hz hl]
  exact (hb (mem_image_of_mem _ ⟨ht,hz⟩)).trans (le_max_left _ _)

end
end ZilberPink.Energy.Dirichlet.TraceDistance

/-! ## Uniform bounds for the harmonic extensions -/

namespace ZilberPink.Energy.Dirichlet

open Matrix Set Filter Hermitian TraceDistance
open scoped ComplexOrder Matrix.Norms.Frobenius Topology
noncomputable section

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {X : FlatCover F Ω}
    {r : ℕ} {P S : Set ℂ} (ρ : ℂ → F →* Mat r) (V : ℂ → Ω → Mat r)

theorem RegularBoundary.family_bounds [Nonempty Ω] (h : RegularBoundary S)
    (hc : IsCompact P) (hs : IsCompact S) (hu : S ⊆ X.base) (hr : 0 < r)
    (hv : ∀ t ∈ P, ∀ a p, V t (X.deck a p) = (ρ t a)ᴴ * V t p * ρ t a)
    (hm : ∀ t ∈ P, ∀ (L : Sheet X) z, z ∈ S → z ∈ L.region →
      MetricGerm (fun p : Point => V p.1 (L.lift p.2)) (t,z)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ P, ∀ H : HarmonicMetric X (ρ t) S,
      (∀ p, X.z p ∈ frontier S → H.value p = V t p) →
      (∀ p, X.z p ∈ S → ‖H.value p‖ ≤ M * (V t p).trace.re ∧
        ‖(H.value p)⁻¹‖ ≤ M * ((V t p)⁻¹).trace.re) ∧
      (∀ (L : Sheet X) z, z ∈ S → z ∈ L.region → Hermitian.density (H.value ∘ L.lift) z ≤ M) := by
  obtain ⟨b,hb,hcost⟩ := cost_bounded ρ V hc hs hu hv hm
  obtain ⟨C,hC,hh⟩ := h.uniform_bounds hs
  let d := Real.sqrt b
  let M := max (2*r * Real.cosh (C*d)) (2*b + C*r*d^2)
  have hM : 0 ≤ M := (by positivity : 0 ≤ 2*b + C*r*d^2).trans (le_max_right _ _)
  refine ⟨M,hM,fun t ht H hf => ?_⟩
  have hG (L : Sheet X) (z : ℂ) (hz : z ∈ S) (hl : z ∈ L.region) :
      MetricGerm (V t ∘ L.lift) z := (hm t ht L z hz hl).spa
  have hT (L : Sheet X) (z : ℂ) (hz : z ∈ S) (hl : z ∈ L.region) :
      pair (V t (L.lift z)) (V t (L.lift z)) (tension (V t ∘ L.lift) z) (tension (V t ∘ L.lift) z) ≤ d^2 ∧
        Hermitian.density (V t ∘ L.lift) z ≤ b := by
    have hp := (hG L z hz hl).positive.self_of_nhds
    have hy := hcost t ht L z hz hl
    rw [show d^2 = b from Real.sq_sqrt hb]
    exact ⟨(le_add_of_nonneg_left (Hermitian.density_nonneg hp)).trans hy,
      (le_add_of_nonneg_right (pair_nonneg hp hp _)).trans hy⟩
  obtain ⟨hd,he⟩ := hh H hu hr (V t) d b (Real.sqrt_nonneg _) (hv t ht) hG hf
    (fun L z hz hl => (hT L z (interior_subset hz) hl).1)
    (fun L z hz hl => (hT L z (hs.isClosed.frontier_subset hz) hl).2)
  refine ⟨?_,fun L z hz hl => (he L z hz hl).trans (le_max_right _ _)⟩
  intro p hp
  obtain ⟨L,hL,hpL⟩ := exists_sheet_at (X := X) p
  have hy : (V t p).PosDef := by
    simpa only [Function.comp_apply,hpL] using (hG L _ hp hL).positive.self_of_nhds
  have hq (A : Mat r) (ha : A.PosDef) :
      2*r * Real.cosh (C*d) * A.trace.re ≤ M * A.trace.re :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) ((norm_nonneg _).trans (norm_le_trace ha))
  have ht' := norm_le_of_delta hr (H.trial.pos p hp) hy (hd p hp)
  exact ⟨ht'.1.trans (hq _ hy),ht'.2.trans (hq _ hy.inv)⟩

end
end ZilberPink.Energy.Dirichlet
