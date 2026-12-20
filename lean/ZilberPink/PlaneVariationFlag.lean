import ZilberPink.PlaneVariationGlobal

/-! Extension of the Hodge filtration in global bundle coordinates. -/

namespace ZilberPink.Coordinates.PlaneVariation.Global

open Filter Matrix HodgeMinors PuncturedLine
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {f : ℂ → X} {V : Variation M d} {hf : Curve M P f} (F : Global V hf)

def H (z : ℂ) := (F.F z)⁻¹ * V.H (f z) (f z)

theorem H_det (z : ℂ) : (F.H z).det ≠ 0 := by
  rw [H,det_mul]
  exact mul_ne_zero ((F.F z).isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr (F.basis z))).ne_zero
    (V.polarized _ _ (V.covers _)).basis

theorem H_native {i : X} {z : ℂ} (h : f z ∈ V.patch i) (p : ℤ) :
    step V.label (F.C i z * V.H i (f z)) p = step V.label (F.H z) p := by
  have he : V.nativeBasis f i z = (V.transition (V.covers _) h).l :=
    inv_eq_right_inv (V.transition h (V.covers _)).lv
  have hs (B C : Mat d) : step V.label (B*C) p = B.mulVec '' step V.label C p := columnSpace_mul ..
  rw [C,H,he,mul_assoc,hs,hs,V.transition_step,hs]

theorem H_end (q : Pole P) (z : ℂ) :
    F.reverse (.inr q) z * ((V.endBasis hf q).B z)⁻¹ * V.H (f z) (f z) = F.H z := by
  change (F.F z)⁻¹ * (V.endBasis hf q).B z * _ * _ = _
  rw [mul_assoc (F.F z)⁻¹,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ((V.endBasis hf q).det z)),mul_one]
  rfl

theorem analytic_flag_regular {z : ℂ} (hz : z ∉ P) :
    ∃ A : ℂ → Mat d, AnalyticAt ℂ A z ∧ (A z).det ≠ 0 ∧
      ∀ᶠ t in 𝓝 z, ∀ l, step V.label (A t) l = step V.label (F.H t) l := by
  let i := f z
  have hi : z ∈ V.nativeChart P f i := ⟨hz,V.covers _⟩
  have hm := hf.near hz (V.openPatch _ _ hi.2)
  obtain ⟨A,hA⟩ := V.transversality i 1 (f ∘ center z) (hf z hz).plot ((tendsto_center z).eventually hm)
  have ha : AnalyticAt ℂ A 0 := analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr (hA.analytic i)
  refine ⟨fun t => F.C i t * A (offset z t),analytic_matrix_mul (F.C_analytic hi)
    (ha.comp_of_eq (analytic_offset z) (offset_self z)),?_,?_⟩
  · rw [det_mul,offset_self]
    exact mul_ne_zero (F.C_det hi) hA.flags.self_of_nhds.1
  filter_upwards [hm,(tendsto_offset z).eventually hA.flags] with t ht hh l
  have hs (B C : Mat d) : step V.label (B*C) l = B.mulVec '' step V.label C l := columnSpace_mul ..
  rw [hs,hh.2 l,Function.comp_apply,Function.comp_apply,center_offset,← hs,F.H_native ht]

theorem extended_flag (q : Pole P) :
    ∃ A : ℂ → Mat d, AnalyticAt ℂ A 0 ∧ (A 0).det ≠ 0 ∧ ∀ᶠ t in 𝓝[≠] (0:ℂ),
      let z := q.back t
      (F.reverse (.inr q) z * A t).det ≠ 0 ∧
        ∀ l, step V.label (F.reverse (.inr q) z * A t) l = step V.label (F.H z) l := by
  obtain ⟨A,hA,h₀,he⟩ := (V.endBasis hf q).extension
  refine ⟨A,hA,h₀,?_⟩
  filter_upwards [he,q.near_back] with t ht hb
  dsimp only
  refine ⟨?_,fun l => ?_⟩
  · rw [det_mul]
    exact mul_ne_zero (F.reverse_det (i := .inr q) hb.1) ht.1
  have hs (B C : Mat d) : step V.label (B*C) l = B.mulVec '' step V.label C l := columnSpace_mul ..
  rw [hs,ht.2 l,← hs,← mul_assoc,F.H_end]

theorem analytic_flag (z : ℂ) :
    ∃ A : ℂ → Mat d, AnalyticAt ℂ A z ∧ (A z).det ≠ 0 ∧
      ∀ᶠ t in 𝓝 z, t ∉ P → ∀ l, step V.label (A t) l = step V.label (F.H t) l := by
  by_cases hz : z ∉ P
  · obtain ⟨A,hA,h₀,he⟩ := F.analytic_flag_regular hz
    exact ⟨A,hA,h₀,he.mono fun _ h _ => h⟩
  push Not at hz
  let q : Pole P := some ⟨z,hz⟩
  have hu : q.u z = 0 := sub_self _
  have ha : AnalyticAt ℂ q.u z := q.analytic_u (by simp [q])
  obtain ⟨A,hA,h₀,he⟩ := F.extended_flag q
  have hq : z ∈ V.logChart P f (.inr q) := Pole.center hz
  refine ⟨fun t => F.reverse (.inr q) t * A (q.u t),
    analytic_matrix_mul (F.reverse_analytic hq) (hA.comp_of_eq ha hu),?_,?_⟩
  · rw [det_mul,hu]
    exact mul_ne_zero (F.reverse_det hq) h₀
  have ht := ha.continuousAt.tendsto
  rw [hu] at ht
  filter_upwards [ht.eventually (eventually_nhdsWithin_iff.mp he)] with t hh hn
  have he' := hh (show q.u t ≠ 0 from sub_ne_zero.mpr (fun he => hn (he.symm ▸ hz)))
  simpa only [q.back_u] using he'.2

theorem meromorphic_flag :
    ∃ A : ℂ → Mat d, (∀ i j, MeromorphicAt (fun t => A t i j) 0) ∧ ∀ᶠ t in 𝓝[≠] (0:ℂ),
      (A t).det ≠ 0 ∧ ∀ l, step V.label (A t) l = step V.label (F.H t⁻¹) l := by
  obtain ⟨A,hA,_,he⟩ := F.extended_flag none
  refine ⟨fun t => F.reverse (.inr none) t⁻¹ * A t,fun i j => ?_,he⟩
  simp only [Matrix.mul_apply]
  refine MeromorphicAt.fun_sum fun k _ => ?_
  exact (F.mero_inv i k).mul (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hA k) j).meromorphicAt

end
end ZilberPink.Coordinates.PlaneVariation.Global
