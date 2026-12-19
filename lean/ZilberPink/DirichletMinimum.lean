import ZilberPink.DirichletStationary

/-!
# The Euler equation from local energy minimality

It suffices to test congruence by a constant matrix
multiplied by a compactly supported bump. These variations
preserve the boundary values and, for small parameters,
positive definiteness.
-/

namespace ZilberPink.Energy.Dirichlet

open Filter Matrix Hermitian Set Metric Function MeasureTheory
open scoped Topology Matrix.Norms.Frobenius ComplexOrder ContDiff

noncomputable section

variable {r : ℕ} {H : ℂ → Mat r} {x : ℂ} {K : Set ℂ}

def LocalMinimum (H : ℂ → Mat r) (x : ℂ) : Prop :=
  ∃ K : Set ℂ, IsCompact K ∧ volume (frontier K) = 0 ∧ x ∈ interior K ∧
    (∀ z ∈ K, MetricGerm H z) ∧ ∀ G : ℂ → Mat r, (∀ z ∈ K, MetricGerm G z) →
      (∀ z ∈ frontier K, G =ᶠ[𝓝 z] H) →
      (∫ z in K, Hermitian.density H z) ≤ ∫ z in K, Hermitian.density G z

private theorem trace_pos {A : Mat r} (hn : A ≠ 0) : 0 < (trPair A Aᴴ).re := by
  have hh := Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose A).trace_nonneg
  refine lt_of_le_of_ne hh.1 fun he => hn ?_
  apply trace_mul_conjTranspose_self_eq_zero_iff.mp
  exact Complex.ext he.symm hh.2.symm

theorem tension_eq_zero_of_probes (hk : IsCompact K) (hb : volume (frontier K) = 0) (hx : x ∈ interior K)
    (hm : ∀ z ∈ K, MetricGerm H z)
    (hp : ∀ (b : ContDiffBump x), tsupport b ⊆ interior K → ∀ A : Mat r, IsLocalMin (flatEnergy K (probe H A b)) 0) :
    tension H x = 0 := by
  by_contra hn
  let A := (tension H x)ᴴ
  let g := fun z => trPair (tension H z) A
  have hp' : 0 < (g x).re := trace_pos hn
  have hc (z : ℂ) (hz : z ∈ K) : ContinuousAt g z := ((hm z hz).tension.current (Smooth.const A)).at.continuousAt
  have ht : ∀ᶠ z in 𝓝 x, z ∈ interior K ∧ 0 < (g z).re :=
    (isOpen_interior.eventually_mem hx).and
      ((Complex.continuous_re.continuousAt.comp (hc x (interior_subset hx))).eventually (lt_mem_nhds hp'))
  obtain ⟨R,hR,hs⟩ := nhds_basis_closedBall.mem_iff.mp ht
  let b : ContDiffBump x := ⟨R/2,R,half_pos hR,half_lt_self hR⟩
  have hh (z : ℂ) (hz : z ∈ tsupport b) : z ∈ interior K ∧ 0 < (g z).re := hs (b.tsupport_eq ▸ hz)
  have hf : tsupport b ⊆ interior K := fun z hz => (hh z hz).1
  have hz (z : ℂ) (hy : z ∈ frontier K) : b z = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hy.2 (hf h)
  let q := fun z => (b z : ℂ) * g z
  have hq (z : ℂ) (hy : z ∈ K) : ContinuousAt q z :=
    (Complex.continuous_ofReal.continuousAt.comp b.continuous.continuousAt).mul (hc z hy)
  have hi : IntegrableOn q K := ContinuousOn.integrableOn_compact hk fun z hy => (hq z hy).continuousWithinAt
  have he : (∫ z in K, q z) = 0 := integral_tension_probe hk hb hm A b.contDiff hz (hp b hf A)
  let f := fun z => (q z).re
  have hv (z : ℂ) : f z = b z * (g z).re := by simp [f,q,Complex.mul_re]
  have hn' (z : ℂ) : 0 ≤ f z := by
    rw [hv]
    by_cases hy : b z = 0
    · simp [hy]
    exact mul_nonneg b.nonneg (hh z (subset_closure hy)).2.le
  have ht' : 0 < ∫ z in K, f z := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall hn') hi.re).mpr
    apply Measure.measure_pos_of_mem_nhds (x := x) volume
    filter_upwards [ht,b.eventuallyEq_one] with y hy he'
    have he'' : b y = 1 := he'
    exact ⟨(by rw [mem_support,hv,he'',one_mul]; exact hy.2.ne'),interior_subset hy.1⟩
  change 0 < (∫ z in K, Complex.reCLM (q z)) at ht'
  rw [Complex.reCLM.integral_comp_comm hi,he,map_zero] at ht'
  exact lt_irrefl 0 ht'

theorem LocalMinimum.harmonic (h : LocalMinimum H x) : tension H x = 0 := by
  obtain ⟨K,hk,hb,hx,hm,hmin⟩ := h
  refine tension_eq_zero_of_probes hk hb hx hm fun b ht A => ?_
  have he : ∀ᶠ t in 𝓝 (0:ℂ), ∀ z ∈ K, MetricGerm (probe H A b) (t,z) := by
    apply hk.eventually_forall_of_forall_eventually
    exact fun z hz => ((hm z hz).probe A b.contDiff).near
  have hy (s z : ℂ) (hz : z ∈ frontier K) : (fun y => probe H A b (s,y)) =ᶠ[𝓝 z] H := by
    have ht' : z ∉ tsupport b := fun hh => hz.2 (ht hh)
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ht'] with w hw
    exact probe_of_zero A hw s
  filter_upwards [he] with t ht
  unfold flatEnergy
  simp only [probe_zero]
  exact hmin _ (fun z hz => (ht z hz).spa) (hy t)

theorem harmonic_of_localMinimum {F : Point → Mat r} {t : ℂ} (h : MetricGerm F (t,x))
    (hm : LocalMinimum (fun z => F (t,z)) x) : cov F (bar Z) (speed F Z) (t,x) = 0 := by
  rw [tension_slice h,hm.harmonic]

end
end ZilberPink.Energy.Dirichlet
