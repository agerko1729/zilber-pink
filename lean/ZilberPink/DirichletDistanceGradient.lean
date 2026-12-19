import ZilberPink.DirichletDistanceBoundary
import ZilberPink.DirichletDistanceBound
import ZilberPink.DirichletDistanceDisk

/-!
# A gradient estimate in terms of a smooth reference field

The geometry is given by exterior tangent disks of uniformly
positive radius and a dense set of directions approaching
each boundary point through the region.
-/

namespace ZilberPink.Energy.Dirichlet

open Matrix Filter Set Hermitian TraceDistance
open scoped ComplexOrder Matrix.Norms.Frobenius Topology
noncomputable section

def ExteriorDisks (S : Set ℂ) (a R : ℝ) : Prop :=
  ∀ z ∈ frontier S, ∃ p : ℂ, a ≤ radiusSq p z ∧ ∀ y ∈ S, radiusSq p z ≤ radiusSq p y ∧ radiusSq p y ≤ R

namespace HarmonicMetric

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {S : Set ℂ} (H : HarmonicMetric X ρ S)
    (hc : IsCompact S) (hs : S ⊆ X.base) (hr : 0 < r) {V : Ω → Mat r}
    (hv : ∀ g p, V (X.deck g p) = (ρ g)ᴴ * V p * ρ g)
    (hm : ∀ (L : Sheet X) z, z ∈ S → z ∈ L.region → MetricGerm (V ∘ L.lift) z)
    (hf : ∀ p, X.z p ∈ frontier S → H.value p = V p)
    {b : ℝ} (hb : 0 ≤ b)
    (ht : ∀ (L : Sheet X) z, z ∈ interior S → z ∈ L.region →
      pair (V (L.lift z)) (V (L.lift z)) (tension (V ∘ L.lift) z) (tension (V ∘ L.lift) z) ≤ b^2)

include hc hs hr hv hm hf hb ht in
theorem disk_bound [Nonempty Ω] {p : ℂ} {a R : ℝ} (ha : 0 < a)
    (he : ∀ y ∈ S, a ≤ radiusSq p y ∧ radiusSq p y ≤ R) :
    ∀ x, X.z x ∈ S → delta (H.value x) (V x) ≤ barrier p a R b (X.z x) := by
  have hl (y : ℂ) (hy : y ∈ S) := barrier_values ha hb (he y hy).1 (he y hy).2
  have hu (y : ℂ) (hy : y ∈ S) := smooth_barrier (ha.trans_le (he y hy).1) a R b
  apply H.distance_bound hc hs hr hv hm (fun y hy => (hu y hy).at.continuousAt.continuousWithinAt)
    (fun y hy => (hl y hy).1)
  · intro x hx
    have hy := hc.isClosed.frontier_subset hx
    have h : (H.value x).PosDef := H.trial.pos x hy
    rw [← hf x hx,(delta_eq hr h h).mpr rfl]
    exact (hl _ hy).1
  exact fun L y hy hz => ⟨hu y (interior_subset hy),b,hb,(hl y (interior_subset hy)).2.2,ht L y hy hz⟩

include hc hs hr hv hm hf hb ht in
theorem reference_gradient [Nonempty Ω] {a R d : ℝ} (ha : 0 < a) (he : ExteriorDisks S a R)
    (hu : ∀ z ∈ frontier S, Dense {v | approaches S z v})
    (hd : ∀ (L : Sheet X) z, z ∈ frontier S → z ∈ L.region → Hermitian.density (V ∘ L.lift) z ≤ d) :
    ∀ (L : Sheet X) z, z ∈ S → z ∈ L.region →
      Hermitian.density (H.value ∘ L.lift) z ≤ 2*d + 2*r*(b^2 * R^4 / (4 * a^3)) := by
  apply H.gradient_bound hc hs
  intro L z hz hl
  obtain ⟨p,h₁,h₂⟩ := he z hz
  have hp := ha.trans_le h₁
  let B := barrier p (radiusSq p z) R b
  have hb' := H.disk_bound hc hs hr hv hm hf hb ht hp h₂
  have hK : ∀ᶠ y in 𝓝 z, y ∈ S → delta ((H.value ∘ L.lift) y) ((V ∘ L.lift) y) ≤ B y := by
    filter_upwards [L.open_region.eventually_mem hl] with y hy hy'
    have hyz := L.proj _ hy
    have k := hb' (L.lift y) (hyz.symm ▸ hy')
    rwa [hyz] at k
  have hS := hc.isClosed.frontier_subset hz
  have hE := hf _ ((L.proj z hl).symm ▸ hz)
  have hZ : B z = 0 := by simp [B,barrier]
  have h := density_contact hr (H.metric L z hS hl) (hm L z hS hl) hE
    (smooth_barrier hp (radiusSq p z) R b) hZ hK (hu z hz)
  rw [speed_barrier hp] at h
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_left (hd L z hz hl) (by norm_num)) ?_)
  gcongr

end HarmonicMetric
end
end ZilberPink.Energy.Dirichlet
