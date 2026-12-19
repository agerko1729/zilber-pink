import ZilberPink.DirichletDistanceCost
import ZilberPink.DirichletDistanceUniform
import ZilberPink.DirichletDistanceRound

/-!
# Uniform estimates for harmonic extensions of varying Dirichlet data

The representations may vary with the parameter. Smoothness
of the reference metrics is tested in local flat frames.
No continuity of the solutions in the parameter is required.
-/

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
