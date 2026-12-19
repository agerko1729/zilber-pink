import ZilberPink.RayDegreeDown
import ZilberPink.RayDegreeCost

/-!
# A common height threshold absorbs the polynomial losses
-/

namespace ZilberPink.Coordinates.JointCusp.RayDegree

open Function Set Filter
open scoped Topology
noncomputable section

open Tower
variable {k d : ℕ} {A : Type*}

theorem possible (S : Finset A) (p : A → Ex k) (ν : Index k → ℤ) :
    ∃ N : ℕ, ∀ a ∈ S, ∀ I, (deg (p a) I : ℤ) ≤ ν I + N := by
  classical
  let f := fun x : A × Index k => ((deg (p x.1) x.2 : ℤ) - ν x.2).toNat
  refine ⟨(S ×ˢ Finset.univ).sup f,fun a ha I => ?_⟩
  have h := Finset.le_sup (f := f) (show (a,I) ∈ S ×ˢ Finset.univ by simp [ha])
  change ((deg (p a) I : ℤ) - ν I).toNat ≤ _ at h
  omega

theorem threshold {ε : ℝ} (he : 0 < ε) (N : ℕ) (D : ℝ) :
    ∃ B : ℝ, 1 < B ∧ D ≤ B ∧ ∀ x ≥ B, Real.exp (-x) ≤ ε ∧ Real.exp (-x) * x^N ≤ 1 := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).eventually (gt_mem_nhds he)
  have h' := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).eventually (gt_mem_nhds zero_lt_one)
  simp only [pow_zero,one_mul] at h
  obtain ⟨B,hB⟩ := eventually_atTop.mp (((eventually_gt_atTop 1).and (eventually_ge_atTop D)).and (h.and h'))
  refine ⟨B,(hB B le_rfl).1.1,(hB B le_rfl).1.2,fun x hx => ?_⟩
  rw [mul_comm]
  exact ⟨(hB x hx).2.1.le,(hB x hx).2.2.le⟩

theorem face_height {y : Index k → ℝ} {T : List (Index k)} {I : Index k} {B : ℝ}
    (hy : admissible y B T) (h : I = Finset.univ ∨ I ∈ T) : B ≤ y I := by
  induction T with
  | nil => rwa [h.resolve_right (by simp)]
  | cons J T ih =>
    by_cases he : I = J
    · subst J; exact first_ge hy
    exact ih hy.2 (h.imp_right fun h => (List.mem_cons.mp h).resolve_left he)
end
end ZilberPink.Coordinates.JointCusp.RayDegree
