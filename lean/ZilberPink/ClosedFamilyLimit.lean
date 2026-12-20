import ZilberPink.ClosedFamilyControl
import ZilberPink.PointMotionAlign

/-! Compactness of polarized splittings at bounded metric trace.
Vanishing differences of gradings give the same limiting splitting. -/

namespace ZilberPink.Coordinates.ClosedFamily

open Set Filter Function Matrix PuncturedLine DiskMetric
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

variable {α : Type} {l : Filter α} {H F : α → Mat r} {B : Mat r}

theorem Bounded.compact (hb : Bounded l w a Q H) (hp : ∀ᶠ i in l, Polarized w a Q (H i)) :
    ∃ K : Set (ℤ → Mat r), IsCompact K ∧ ∀ᶠ i in l, parts a (H i) ∈ K := by
  obtain ⟨C,_,hC⟩ := hb
  choose D hd he using exists_parts_bound Q
  let K := {P : ℤ → Mat r | ∀ p j k, P p j k ∈ Metric.closedBall 0 (D j k * (r*C))}
  have hk : IsCompact K := isCompact_pi_infinite fun _ => isCompact_pi_infinite fun j =>
    isCompact_pi_infinite fun k => isCompact_closedBall _ _
  refine ⟨K,hk,?_⟩
  filter_upwards [hp,hC] with i hi hc p j k
  rw [mem_closedBall_zero_iff]
  exact (he j k _ _ _ _ hi).trans (mul_le_mul_of_nonneg_left (trace_of_diagonal hc) (hd j k))

theorem Bounded.frame {L : Ultrafilter α} (hb : Bounded (L : Filter α) w a Q H)
    (hp : ∀ᶠ i in (L : Filter α), Polarized w a Q (H i)) :
    ∃ B, Polarized w a Q B ∧ Tendsto (fun i => parts a (H i)) (L : Filter α) (𝓝 (parts a B)) := by
  obtain ⟨K,hK,h⟩ := hb.compact hp
  let f := fun i => parts a (H i)
  obtain ⟨P,_,ht⟩ := hK.ultrafilter_le_nhds (L.map f) (le_principal_iff.mpr h)
  change Tendsto f (L : Filter α) (𝓝 P) at ht
  have hP := Splits.of_cluster (hp.mono fun _ hi => splits_parts hi) ht.mapClusterPt
  have hc : Continuous (align a P) := (continuous_align a).comp (continuous_const.prodMk continuous_id)
  have hd : (align a P P).det ≠ 0 := by rw [hP.align_self,det_one]; exact one_ne_zero
  obtain ⟨i,hi,hd⟩ := (hp.and (ht.eventually (hc.matrix_det.continuousAt.eventually_ne hd))).exists
  let B := align a P (parts a (H i)) * H i
  have hB : B.det ≠ 0 := by rw [show B = _ * H i from rfl,det_mul]; exact mul_ne_zero hd hi.basis
  have he : parts a B = P := hP.parts_align hi hd
  rw [← he] at ht hP
  exact ⟨B,hP.polarized hB hi,ht⟩

theorem Bounded.same_limit (hb : Bounded l w a Q H) (hB : Polarized w a Q B)
    (hh : ∀ᶠ i in l, Polarized w a Q (H i)) (hf : ∀ᶠ i in l, Polarized w a Q (F i))
    (ht : Tendsto (fun i => parts a (F i)) l (𝓝 (parts a B)))
    (he : Tendsto (fun i => grade w a (H i) - grade w a (F i)) l (𝓝 0)) :
    Tendsto (fun i => parts a (H i)) l (𝓝 (parts a B)) := by
  obtain ⟨K,hK,h⟩ := hb.compact hh
  apply hK.tendsto_nhds_of_unique_mapClusterPt h
  intro P _ hP
  have hp := Splits.of_cluster (hh.mono fun _ hi => splits_parts hi) hP
  obtain ⟨L,hL,hq⟩ := mapClusterPt_iff_ultrafilter.mp hP
  have hv := ht.mono_left hL
  have hu := (hf.and hh).filter_mono hL
  have hx (p q : ℤ) (hn : p ≠ q) : P p * parts a B q = 0 := by
    have h₁ := tendsto_pi_nhds.mp hq p
    have h₂ := tendsto_pi_nhds.mp hv q
    have h₃ := ((h₁.mul (he.mono_left hL)).mul h₂).const_smul ((2*(p-q):ℤ):ℂ)⁻¹
    simp only [mul_zero,zero_mul,smul_zero] at h₃
    exact tendsto_nhds_unique (h₁.mul h₂) (h₃.congr' (hu.mono fun _ hi => (parts_cross_grade hi.1 hi.2 hn).symm))
  have hs : (∑ p ∈ Finset.univ.image a, P p) = 1 := by
    simpa only [align,hp.mul,ite_true] using hp.align_self
  have ht : (∑ p ∈ Finset.univ.image a, parts a B p) = 1 := by
    simpa only [align,(splits_parts hB).mul,ite_true] using (splits_parts hB).align_self
  have hy : align a P (parts a B) = 1 := by
    rw [align,← hs]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hk : ∑ q ∈ Finset.univ.image a, P p * parts a B q = P p := by rw [←Finset.mul_sum,ht,mul_one]
    rwa [Finset.sum_eq_single_of_mem p hp (fun q _ hn => hx p q hn.symm)] at hk
  simpa only [hy,one_mul] using (hp.parts_align hB (by simp [hy])).symm

end
end ZilberPink.Coordinates.ClosedFamily
