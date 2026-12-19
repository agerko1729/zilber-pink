import ZilberPink.MHConjugation
import ZilberPink.MONormalizer

/-!
# Finite images on algebraic matrix groups

A regular map with finite image on a Zariski dense subset
has the same image on its closure in GL. A conjugacy orbit
is finite exactly when the Lie algebra centralizes the matrix.
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology

variable {r s : ℕ} {S G : Set (Mat r)} {F : Mat r → Mat s} {T : Mat r}

theorem image_frameClosure_of_finite (hd : ∀ A ∈ S, A.det ≠ 0) (hr : ∀ i j, FrameRegular (fun A => F A i j))
    (hf : (F '' S).Finite) : F '' frameClosure S = F '' S := by
  classical
  refine Subset.antisymm ?_ (image_mono (fun A ha => ⟨hd A ha, MatrixWords.subset_affine _ ha⟩))
  rintro _ ⟨A, hA, rfl⟩
  by_contra hn
  let K := F '' S
  letI : Fintype K := hf.fintype
  have he (B : K) : ∃ i j, F A i j ≠ B.val i j := by
    by_contra! hh
    exact hn (show F A ∈ K from (Matrix.ext hh).symm ▸ B.property)
  choose i j hij using he
  let f := fun (B : K) (D : Mat r) => F D (i B) (j B) + -B.val (i B) (j B)
  have hp := FrameRegular.prod Finset.univ (show ∀ B, FrameRegular (f B) from fun B =>
    (hr _ _).add (FrameRegular.const _))
  have hz : ∀ C ∈ S, ∏ B : K, f B C = 0 := by
    intro C hC
    let B : K := ⟨F C, C, hC, rfl⟩
    exact Finset.prod_eq_zero (Finset.mem_univ B) (add_neg_cancel _)
  have hne : ∏ B : K, f B A ≠ 0 := Finset.prod_ne_zero_iff.mpr fun B _ => by
    simpa only [f, ← sub_eq_add_neg, sub_ne_zero] using hij B
  exact hne (hp.zero_of_mem_closure hd hz hA)

theorem RationalGroup.finite_conjugate_orbit_iff (hG : RationalGroup G) :
    ((fun A : Mat r => A * T * A⁻¹) '' G).Finite ↔ ∀ X ∈ lie G, Commute X T := by
  refine ⟨?_, hG.finite_conjugate_orbit⟩
  rintro hf X ⟨f, hf₀, hfm, ha⟩
  let K := (fun A : Mat r => A * T * A⁻¹) '' G
  have hc : ContinuousAt f 0 :=
    continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (ha i j).1.continuousAt
  have hi : ContinuousAt (fun A : Mat r => A⁻¹) (f 0) := by
    apply continuousAt_matrix_inv
    rw [hf₀, Matrix.det_one, Ring.inverse_eq_inv']
    exact continuousAt_inv₀ one_ne_zero
  have ht : Tendsto (fun t => f t * T * (f t)⁻¹) (𝓝 0) (𝓝 T) := by
    simpa only [hf₀, inv_one, one_mul, mul_one, Function.comp_def] using
      (hc.tendsto.mul_const T).mul (hi.comp hc).tendsto
  have hh : ∀ᶠ C in 𝓝 T, C ∉ K \ {T} :=
    (hf.subset (show K \ {T} ⊆ K from fun _ h => h.1)).isClosed.isOpen_compl.mem_nhds (by simp)
  have hm : ∀ᶠ t in 𝓝 0, f t * T = T * f t := by
    filter_upwards [hfm, ht.eventually hh] with t h' hw
    have he : f t * T * (f t)⁻¹ = T := by
      by_contra hn
      exact hw ⟨⟨_, h', rfl⟩, hn⟩
    rw [← mul_one (f t * T), ← Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hG.det_ne h')),
      ← mul_assoc, he]
  let q := fun t : ℂ => t⁻¹ • (f t - 1)
  have hq : Tendsto q (𝓝[≠] 0) (𝓝 X) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have h := (ha i j).1.differentiableAt.hasDerivAt.tendsto_slope_zero
    simpa only [q, Matrix.smul_apply, Matrix.sub_apply, zero_add, (ha i j).2, hf₀] using h
  have he : (fun t => T * q t) =ᶠ[𝓝[≠] 0] (fun t => q t * T) := by
    filter_upwards [hm.filter_mono nhdsWithin_le_nhds] with t ht
    simp only [q, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, ht]
  exact tendsto_nhds_unique (hq.mul_const T) ((hq.const_mul T).congr' he)

end ZilberPink.Coordinates
