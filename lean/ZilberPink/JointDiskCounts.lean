import ZilberPink.JointDiskClasses
import ZilberPink.CountEquations
import ZilberPink.ADAKernel

/-!
# Analytic count thresholds at a smooth divisor

As in `CountEquations`, test subsets of the finite list.
Vectors killed by the logarithm can be tested in the
untwisted holomorphic frame, including at the boundary.
-/

namespace ZilberPink.Coordinates.WeightEstimate.Pencils

open ComplexGerms Filter Set Matrix HodgeMinors
open scoped Matrix.Norms.Elementwise Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {r : ℕ}
    {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {H : E → ℂ → Mat r} {N : Mat r}

private theorem zerosAt_vectors {F : E → Mat r} {b : E} (ha : AnalyticAt ℂ F b)
    (hd : (F b).det ≠ 0) (U : Finset (Vec r)) :
    ZerosAt {z | ∀ v ∈ U, v ∈ step a (F z) 0} b := by
  classical
  have hi (i j) := analyticAt_pi_iff.mp (analyticAt_pi_iff.mp ((analytic_inv_frame_at hd).comp ha) i) j
  let q := fun (p : Vec r × Fin r) z => ((F z)⁻¹).mulVec p.1 p.2
  let T := Finset.univ.filter (fun i => ¬ 0 ≤ a i)
  refine ⟨(U ×ˢ T).image q, ?_, ?_⟩
  · intro f hf
    obtain ⟨⟨v, i⟩, _, rfl⟩ := Finset.mem_image.mp hf
    change AnalyticAt ℂ (fun z => ∑ j, (F z)⁻¹ i j * v j) b
    exact Finset.analyticAt_fun_sum _ fun j _ => (hi i j).fun_mul analyticAt_const
  filter_upwards [(continuous_id.matrix_det.continuousAt.comp ha.continuousAt).eventually_ne hd] with z hz
  simp only [Finset.forall_mem_image, Finset.mem_product, Prod.forall, q, T,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h v i hvi
    exact (mem_step_iff a _ (isUnit_iff_ne_zero.mpr hz) _ v).mp (h v hvi.1) i hvi.2
  · intro h v hv
    exact (mem_step_iff a _ (isUnit_iff_ne_zero.mpr hz) _ v).mpr fun i hi => h v i ⟨hv, hi⟩

theorem count_equations (h : Pencils 0 a Q H N) (hj : Joint a H) (K l : ℕ) :
    ∃ A : Set (ℂ × E), ZerosAt A 0 ∧ ∀ᶠ x in 𝓝 0, x.1 ≠ 0 →
      (x ∈ A ↔ l ≤ (boundedVectors a Q (disk H x) K).ncard) := by
  classical
  obtain ⟨F,hF,hk⟩ := h.finite_near hj (p := 0) (by simp)
  obtain ⟨S,hS⟩ := hk K
  let T := S.filter fun v => Tensor.IntegralVec v ∧ (pairing Q v v).re ≤ K ∧ N.mulVec v = 0
  let L := T.powerset.filter (fun U => l ≤ U.card)
  let A := fun U : Finset (Vec r) => {z | ∀ v ∈ U, v ∈ step a (F z) 0}
  refine ⟨⋃ U ∈ L, A U, ZerosAt.biUnion L A (fun U _ => zerosAt_vectors hF.analytic hF.det U),?_⟩
  filter_upwards [hS,hF.branches] with z hs hb hz
  have he : step a (phase N (logCoord z.1) * F z) 0 = step a (disk H z) 0 :=
    hb _ (exp_turn_logCoord hz) 0
  let W := T.filter fun v => v ∈ step a (F z) 0
  have hh : boundedVectors a Q (disk H z) K = (W : Set (Vec r)) := by
    ext v
    constructor
    · rintro ⟨hi,hf,hq⟩
      obtain ⟨hv,hn,_⟩ := hs hz v hi hf hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hv,hi,hq,hn⟩,(kernel_step h.nilp hn ..).mp (he.symm ▸ hf)⟩
    intro hx
    obtain ⟨hv,hf⟩ := Finset.mem_filter.mp hx
    obtain ⟨_,hi,hq,hn⟩ := Finset.mem_filter.mp hv
    exact ⟨hi,he ▸ (kernel_step h.nilp hn ..).mpr hf,hq⟩
  rw [hh,ncard_coe_finset]
  constructor
  · intro hx
    obtain ⟨U,hU,hv⟩ := mem_iUnion₂.mp hx
    obtain ⟨htu,hl⟩ := Finset.mem_filter.mp hU
    exact hl.trans (Finset.card_le_card fun v h => Finset.mem_filter.mpr ⟨(Finset.mem_powerset.mp htu) h,hv v h⟩)
  intro hl
  refine mem_iUnion₂.mpr ⟨W,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset ..),hl⟩,?_⟩
  exact fun _ hu => (Finset.mem_filter.mp hu).2

end ZilberPink.Coordinates.WeightEstimate.Pencils
