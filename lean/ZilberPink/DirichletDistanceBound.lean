import ZilberPink.DirichletDistanceEstimate
import ZilberPink.DirichletBochnerBound

/-!
# Comparison with a supersolution on the base of a flat cover
-/

namespace ZilberPink.Energy.Dirichlet

open Matrix Filter Set Hermitian TraceDistance
open scoped ComplexOrder Matrix.Norms.Frobenius Topology
noncomputable section

namespace TraceDistance

theorem delta_change {r : ℕ} {T : Mat r} (ht : IsUnit T.det) (A B : Mat r) :
    delta (Tᴴ*A*T) (Tᴴ*B*T) = delta A B := by
  have hh : IsUnit Tᴴ.det := by simpa [det_conjTranspose] using ht
  have he (X Y : Mat r) : ((Tᴴ*X*T)⁻¹ * (Tᴴ*Y*T)).trace = (X⁻¹*Y).trace := by
    simp only [Matrix.mul_inv_rev,mul_assoc,← mul_assoc Tᴴ⁻¹ Tᴴ,nonsing_inv_mul _ hh,one_mul]
    rw [trace_mul_comm T⁻¹,mul_assoc,mul_assoc,mul_nonsing_inv _ ht,mul_one]
  simp only [delta,q,he]

end TraceDistance

namespace HarmonicMetric

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {S : Set ℂ} (H : HarmonicMetric X ρ S)

theorem distance_bound [Nonempty Ω] (hc : IsCompact S) (hs : S ⊆ X.base) (hr : 0 < r) {V : Ω → Mat r}
    (hv : ∀ a p, V (X.deck a p) = (ρ a)ᴴ * V p * ρ a)
    (hm : ∀ (L : Sheet X) z, z ∈ S → z ∈ L.region → MetricGerm (V ∘ L.lift) z)
    {B : ℂ → ℝ} (hB : ContinuousOn B S) (hb : ∀ x ∈ S, 0 ≤ B x)
    (hf : ∀ p, X.z p ∈ frontier S → delta (H.value p) (V p) ≤ B (X.z p))
    (ht : ∀ (L : Sheet X) z, z ∈ interior S → z ∈ L.region → Smooth B z ∧
      ∃ b : ℝ, 0 ≤ b ∧ Weak.lap B z ≤ -b ∧
        pair (V (L.lift z)) (V (L.lift z)) (tension (V ∘ L.lift) z) (tension (V ∘ L.lift) z) ≤ b^2) :
    ∀ p, X.z p ∈ S → delta (H.value p) (V p) ≤ B (X.z p) := by
  obtain ⟨T,hT⟩ := exists_center_sheets X
  let d := fun z => delta (H.value ((T z).lift z)) (V ((T z).lift z))
  have he (p : Ω) : d (X.z p) = delta (H.value p) (V p) := by
    obtain ⟨a,_,ha⟩ := (T (X.z p)).exists_label (hT _ (X.proj p).property)
    calc
      d (X.z p) = delta (H.value (X.deck a ((T (X.z p)).lift (X.z p))))
          (V (X.deck a ((T (X.z p)).lift (X.z p)))) := by
            rw [H.equivariant,hv,delta_change (unit_rep ρ a)]
      _ = _ := by rw [ha]
  have hk (L : Sheet X) (z : ℂ) (hz : z ∈ L.region) :
      d =ᶠ[𝓝 z] fun x => delta (H.value (L.lift x)) (V (L.lift x)) := by
    filter_upwards [L.open_region.eventually_mem hz] with y hy
    simpa only [L.proj y hy] using he (L.lift y)
  have hC : ContinuousOn d S := by
    intro z hz
    have hl := hT z (hs hz)
    have h := H.metric _ _ hz hl
    have k := hm _ _ hz hl
    have hu : ContinuousAt (fun x => delta (H.value ((T z).lift x)) (V ((T z).lift x))) z :=
      continuous_potential (smooth_Q h k).at.continuousAt (by positivity : 0 < 2*(r:ℝ))
        (le_q h.positive.self_of_nhds k.positive.self_of_nhds)
    exact (hu.congr_of_eventuallyEq (hk (T z) z hl)).continuousWithinAt
  have hbd (z : ℂ) (hz : z ∈ frontier S) : (d - B) z ≤ 0 := by
    obtain ⟨p,hp⟩ := X.onto ⟨z,hs (hc.isClosed.frontier_subset hz)⟩
    have hzp : X.z p = z := congrArg Subtype.val hp
    subst z
    exact sub_nonpos.mpr ((he p).le.trans (hf p hz))
  have hsub (z : ℂ) (hz : z ∈ interior S) (hp : 0 < (d-B) z) : Smooth (d-B) z ∧ 0 ≤ Weak.lap (d-B) z := by
    have hy := interior_subset hz
    have hl := hT z (hs hy)
    have h := H.metric _ _ hy hl
    have k := hm _ _ hy hl
    have hu := hk (T z) z hl
    have hn : H.value ((T z).lift z) ≠ V ((T z).lift z) := by
      intro heq
      have hw : d z = 0 := (delta_eq hr h.positive.self_of_nhds k.positive.self_of_nhds).mpr heq
      exact ((hb z hy).trans_lt (sub_pos.mp hp)).ne' hw
    obtain ⟨hG,b,hb',hL,hA⟩ := ht (T z) z hz hl
    obtain ⟨hd,hd'⟩ := lap_delta hr h k (H.harmonic _ _ hz hl) hn hb' hA
    have hD := hd.congr hu
    have hN : -b ≤ Weak.lap d z := hd'.trans_eq (lap_congr hu).symm
    refine ⟨hD.sub hG,?_⟩
    have hg := lap_linear hD hG (-1)
    rw [neg_one_smul,← sub_eq_add_neg,neg_one_mul,← sub_eq_add_neg] at hg
    rw [hg]
    exact sub_nonneg.mpr (hL.trans hN)
  have h := weak_maximum hc (hC.sub hB) hbd hsub
  exact fun p hp => (he p).symm.le.trans (sub_nonpos.mp (h (X.z p) hp))

end HarmonicMetric
end
end ZilberPink.Energy.Dirichlet
