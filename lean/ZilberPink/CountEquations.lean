import ZilberPink.BoundedVectors
import ZilberPink.ComplexGerms

/-!
# Equations for upper level sets of a Hodge class count

In a neighborhood of a polarized flag, a finite list of
vectors suffices. Test all subsets of this list of the
required size by simultaneous filtration equations.
-/

namespace ZilberPink.Coordinates

open ComplexGerms Filter Set
open scoped Topology

variable {n r : ℕ} {b : Vec n} {F : Vec n → Mat r} {a : Fin r → ℤ}
    {Q : Matrix (Fin r) (Fin r) ℚ}

private theorem zerosAt_vectors_in_step (ha : ∀ i j, AnalyticAt ℂ (fun z => F z i j) b)
    (hd : (F b).det ≠ 0) (U : Finset (Vec r)) :
    ZerosAt {z | ∀ v ∈ U, v ∈ step a (F z) 0} b := by
  classical
  have hi (i j) : AnalyticAt ℂ (fun z => (F z)⁻¹ i j) b := by
    let G := fun z => F (b + z)
    have hg (k l) : AnalyticAt ℂ (fun z => G z k l) 0 :=
      (ha k l).comp_of_eq (analyticAt_const.fun_add analyticAt_id) (add_zero b)
    have h := analytic_inverse_frame hg (by simpa only [G, add_zero] using hd) i j
    have hs : AnalyticAt ℂ (fun z : Vec n => z - b) b := analyticAt_id.fun_sub analyticAt_const
    simpa only [G, Function.comp_def, add_sub_cancel] using h.comp_of_eq hs (sub_self b)
  have hc : ContinuousAt F b :=
    continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (ha i j).continuousAt
  let q := fun (p : Vec r × Fin r) z => ((F z)⁻¹).mulVec p.1 p.2
  let T := Finset.univ.filter (fun i => ¬ 0 ≤ a i)
  refine ⟨(U ×ˢ T).image q, ?_, ?_⟩
  · intro f hf
    obtain ⟨⟨v, i⟩, _, rfl⟩ := Finset.mem_image.mp hf
    change AnalyticAt ℂ (fun z => ∑ j, (F z)⁻¹ i j * v j) b
    exact Finset.analyticAt_fun_sum _ fun j _ => (hi i j).fun_mul analyticAt_const
  filter_upwards [(continuous_id.matrix_det.continuousAt.comp hc).eventually_ne hd] with z hz
  simp only [Finset.forall_mem_image, Finset.mem_product, Prod.forall, q, T,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h v i hvi
    exact (mem_step_iff a _ (isUnit_iff_ne_zero.mpr hz) _ v).mp (h v hvi.1) i hvi.2
  · intro h v hv
    exact (mem_step_iff a _ (isUnit_iff_ne_zero.mpr hz) _ v).mpr fun i hi => h v i ⟨hv, hi⟩

/-- Upper level sets of the class count agree locally with an
analytic zero set wherever the frame displays a polarizable flag. -/
theorem exists_count_equations (ha : ∀ i j, AnalyticAt ℂ (fun z => F z i j) b)
    (hp : F b ∈ polarizedFrames 0 a Q) (K l : ℕ) :
    ∃ S : Set (Vec n), ZerosAt S b ∧ ∀ᶠ z in 𝓝 b, F z ∈ polarizedFrames 0 a Q →
      (z ∈ S ↔ l ≤ (boundedVectors a Q (F z) K).ncard) := by
  classical
  have hc : ContinuousAt F b :=
    continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (ha i j).continuousAt
  let T := (finite_boundedVectors hp K).toFinset
  let L := T.powerset.filter (fun U => l ≤ U.card)
  let A := fun U : Finset (Vec r) => {z | ∀ v ∈ U, v ∈ step a (F z) 0}
  refine ⟨⋃ U ∈ L, A U, ZerosAt.biUnion L A (fun U _ => zerosAt_vectors_in_step ha hp.1 U), ?_⟩
  filter_upwards [hc.eventually (eventually_boundedVectors_subset hp K)] with z hz hpol
  have hf := finite_boundedVectors hpol K
  constructor
  · intro h
    obtain ⟨U, hU, h⟩ := mem_iUnion₂.mp h
    obtain ⟨hUT, hl⟩ := Finset.mem_filter.mp hU
    have hsub : (U : Set (Vec r)) ⊆ boundedVectors a Q (F z) K := by
      intro v hv
      have hb := (finite_boundedVectors hp K).mem_toFinset.mp (Finset.mem_powerset.mp hUT hv)
      exact ⟨hb.1, h v hv, hb.2.2⟩
    exact hl.trans ((ncard_coe_finset U).symm.le.trans (ncard_le_ncard hsub hf))
  · intro h
    refine mem_iUnion₂.mpr ⟨hf.toFinset, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_powerset.mpr fun _ hv =>
        (finite_boundedVectors hp K).mem_toFinset.mpr (hz hpol (hf.mem_toFinset.mp hv))
    · rwa [ncard_eq_toFinset_card _ hf] at h
    · exact fun _ hv => (hf.mem_toFinset.mp hv).2.1

end ZilberPink.Coordinates
