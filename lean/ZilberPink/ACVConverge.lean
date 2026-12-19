import ZilberPink.ACVGrowth

/-! # Limits of marked subspaces and pairings -/

namespace ZilberPink.Coordinates.WeightEstimate

open Filter Matrix FiniteMonodromy
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}
    {F : ℕ → Mat r} {P : ℕ → Matrix (Fin r) (Fin r) ℚ} {l : Filter ℕ}
    {u v : Vec r} {U V : ℕ → Vec r}

theorem tendsto_inverse (hB : B.det ≠ 0) (h : Tendsto F l (𝓝 B)) :
    Tendsto (fun n => (F n)⁻¹) l (𝓝 B⁻¹) := by
  have hi : ContinuousAt Inv.inv B := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hB
  exact hi.tendsto.comp h

theorem columns_limit [l.NeBot] (hB : B.det ≠ 0) (hf : Tendsto F l (𝓝 B))
    (hu : Tendsto U l (𝓝 u)) {S : Set (Fin r)}
    (he : ∀ᶠ n in l, U n ∈ columnSpace (F n) S) : u ∈ columnSpace B S := by
  have hd := hf.eventually (continuous_id.matrix_det.continuousAt.eventually_ne hB)
  apply (mem_columns hB _ _).mpr
  intro i hi
  refine isClosed_singleton.mem_of_tendsto (tendsto_pi_nhds.mp (tendsto_action (tendsto_inverse hB hf) hu) i) ?_
  filter_upwards [he,hd] with n hn hd
  exact (mem_columns hd _ _).mp hn i hi

theorem tendsto_pairing (h : Tendsto (fun n => (P n).map (algebraMap ℚ ℂ)) l (𝓝 (Q.map (algebraMap ℚ ℂ))))
    (hu : Tendsto U l (𝓝 u)) (hv : Tendsto V l (𝓝 v)) :
    Tendsto (fun n => pairing (P n) (U n) (V n)) l (𝓝 (pairing Q u v)) := by
  simp only [pairing_eq_dotProduct]
  exact tendsto_finsetSum _ fun i _ => (tendsto_pi_nhds.mp hu i).mul (tendsto_pi_nhds.mp (tendsto_action h hv) i)

theorem det_ne_of_positive (hd : B.det ≠ 0)
    (hr : ∀ p v, v ∈ piece a B p → star v ∈ piece a B (w - p))
    (ho : ∀ p q v u, v ∈ piece a B p → u ∈ piece a B q → p + q ≠ w → pairing Q v u = 0)
    (he : ∀ p v, v ∈ piece a B p → v ≠ 0 → 0 < energy w p Q v) : Q.det ≠ 0 := by
  intro hh
  have hz : (Q.map (algebraMap ℚ ℂ)).transpose.det = 0 := by
    rw [det_transpose]
    change ((algebraMap ℚ ℂ).mapMatrix Q).det = 0
    rw [← (algebraMap ℚ ℂ).map_det,hh,map_zero]
  obtain ⟨v,hv,hk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  obtain ⟨p,hp,hn⟩ : ∃ p ∈ Finset.univ.image a, hodgeComponent a B v p ≠ 0 := by
    by_contra! h
    exact hv ((sum_hodgeComponent a hd v).symm.trans (Finset.sum_eq_zero h))
  let u := hodgeComponent a B v p
  have hu : u ∈ piece a B p := hodgeComponent_mem ..
  have hz' : pairing Q v (star u) = 0 := by
    rw [pairing_eq_dotProduct,← dotProduct_transpose_mulVec,hk,dotProduct_zero]
  have he' : pairing Q v (star u) = pairing Q u (star u) := by
    conv_lhs => rw [← sum_hodgeComponent a hd v]
    rw [pairing_eq_dotProduct,sum_dotProduct,Finset.sum_eq_single_of_mem p hp]
    · exact (pairing_eq_dotProduct ..).symm
    intro q _ hq
    rw [← pairing_eq_dotProduct,ho _ _ _ _ (hodgeComponent_mem ..) (hr _ _ hu) (by omega)]
  have ht := he _ _ hu hn
  rw [energy,← he',hz',mul_zero,Complex.zero_re] at ht
  exact lt_irrefl _ ht

end ZilberPink.Coordinates.WeightEstimate
