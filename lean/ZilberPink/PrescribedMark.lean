import ZilberPink.PrescribedPrime
import ZilberPink.PrescribedKernel
import ZilberPink.ParallelSample

/-!
# Bounded algebraic marks in the given component of the test region
-/

namespace ZilberPink.Coordinates

open Set Function Filter Module PathCover ProjectiveModel PrimeChart
open RiemannCover GaloisPacket LevelReturn Precision Locus Separation
open scoped Topology
noncomputable section

namespace PrescribedCurve

open MvPolynomial RealSampling Metric
variable {n : ℕ} {I : Ultrafilter ℕ} {u : ℕ → ℕ} {z : ℕ → Vec (n+1)}
    {Q : ℕ → Finset (JetRing ((n+1)+(n+1)))} {C : ℕ → PrescribedCurve n}

theorem Low.exists_marks (D : Low I u C) (hu : Tendsto u (I : Filter ℕ) atTop)
    (hQ : LowHeightList I u Q) (hz : ∀ᶠ a in (I : Filter ℕ), z a ∈ (C a).base ∩ Locus.positive (Q a)) :
    ∃ d e : ℕ → ℕ, Subpower I d u ∧ Subpower I e u ∧ ∀ᶠ a in (I : Filter ℕ), ∃ B : (C a).Mark,
      ArithmeticCost B.center (d a) (d a) ∧ finrank ℚ B.J ≤ e a ∧ JoinedIn ((C a).base ∩ Locus.positive (Q a)) (z a) B.center := by
  classical
  let R := fun a => insert (normTest (C a).pole) (Q a)
  have hR : LowHeightList I u R := low_insert hu (low_normTest hu D.pole) hQ
  have hp : ∀ᶠ a in (I : Filter ℕ), z a ∈ Locus.positive (R a) := by
    filter_upwards [hz] with a h f hf
    rcases Finset.mem_insert.mp hf with rfl | hf
    · rw [normTest_eval,sq_pos_iff,norm_ne_zero_iff]
      exact (((C a).equations _).mp h.1).1
    exact h.2 _ hf
  obtain ⟨N⟩ := exists_maximalSystem hu z
  obtain ⟨v,⟨d,hd,hcost⟩,h⟩ := N.exists_reachable_sample hu hR hp
  refine ⟨d,_,hd,D.field.mul hd,?_⟩
  filter_upwards [h,hcost,D.prime N hu (hz.mono fun _ h => h.1)] with a h hc he
  have hj : JoinedIn ((C a).base ∩ Locus.positive (Q a)) (z a) (v a) := by
    apply h.mono
    intro w hw
    have hn := hw.1.1 _ (Finset.mem_insert_self ..)
    rw [normTest_eval,sq_pos_iff,norm_ne_zero_iff] at hn
    exact ⟨he w hw.2 hn,fun t ht => hw.1.1 t (Finset.mem_insert_of_mem ht)⟩
  obtain ⟨x,hx⟩ := (C a).range_pos.symm ▸ hj.target_mem.1
  obtain ⟨J,hJ,_,hv,he,_⟩ := show ArithmeticCost _ _ _ from hc
  letI := hJ
  let T := (C a).J ⊔ J
  letI : NumberField T := NumberField.of_module_finite ℚ _
  let B : (C a).Mark := ⟨(C a).M.value x,T,le_sup_left,fun i => (le_sup_right : J ≤ T) (hx.symm ▸ hv i)⟩
  have he' : B.center = v a := hx
  refine ⟨B,he'.symm ▸ hc,?_,he'.symm ▸ hj⟩
  exact (IntermediateField.finrank_sup_le ..).trans (Nat.mul_le_mul_left _ he)

end PrescribedCurve
end
end ZilberPink.Coordinates
