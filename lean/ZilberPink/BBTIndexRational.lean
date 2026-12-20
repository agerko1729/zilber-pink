import ZilberPink.BBTIndexGrowth

/-!
# Growth of a continuous function given off one fiber by a Laurent polynomial
-/

namespace ZilberPink.RiemannCover.LineProjection
open Set Filter Metric
open scoped Topology
noncomputable section

variable {Ω : Type} [TopologicalSpace Ω] {B : LineProjection Ω} {f F : Ω → ℂ} {c : ℂ}
    {n : ℕ} {q : Fin n → Polynomial ℂ}

theorem controlled_of_laurent (h : B.Controlled f) (hc : c ∈ B.P)
    (hF : ∀ x, B.j x = c → ContinuousAt F x)
    (he : ∀ x, B.j x ≠ c → F x = ∑ i, f x ^ i.val * (q i).eval (B.j x - c)⁻¹) :
    B.Controlled F := by
  have ho (x : Ω) (hx : B.j x ≠ c) : ∀ᶠ y in 𝓝 x, B.j y ≠ c :=
    B.proper.continuous.continuousAt.eventually_ne hx
  have cont : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : B.j x = c
    · exact hF x hx
    have h₁ : ContinuousAt (fun y => ∑ i, f y ^ i.val * (q i).eval (B.j y - c)⁻¹) x :=
      tendsto_finsetSum _ fun i _ => (h.continuous.continuousAt.pow _).mul
        ((q i).continuous.continuousAt.comp_of_eq
          ((B.proper.continuous.continuousAt.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hx)) rfl)
    exact h₁.congr_of_eventuallyEq ((ho x hx).mono fun y hy => he y hy)
  refine ⟨cont,fun x hx => ?_,?_⟩
  · have hn : B.j x ≠ c := fun hz => hx (hz.symm ▸ hc)
    obtain ⟨g,hg,he'⟩ := h.germ x hx
    refine ⟨fun z => ∑ i, g z ^ i.val * (q i).eval (z - c)⁻¹,?_,?_⟩
    · exact Finset.analyticAt_fun_sum _ fun i _ => (hg.pow _).mul
        (((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hn)).aeval_polynomial (q i))
    filter_upwards [he',ho x hn] with y hy hy'
    rw [he y hy',hy]
    rfl
  let w := fun y => if ‖B.j y-c‖ ≤ 1 then 0 else (B.j y - c)⁻¹
  have hw : Grows B.j w := Grows.of_bound (C := 1) (N := 0) fun y => by
    simp only [w,pow_zero,mul_one]
    split
    · simp
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_lt (lt_of_not_ge ‹_›))
  obtain ⟨M,d,hM,hm⟩ := Grows.sum Finset.univ fun i _ => (h.growth.pow i.val).mul (hw.eval (q i))
  obtain ⟨D,hD⟩ := (B.proper.isCompact_preimage (isCompact_closedBall c 1)).bddAbove_image cont.norm.continuousOn
  refine ⟨max M D,d,le_max_of_le_left hM,fun x => ?_⟩
  by_cases hx : ‖B.j x - c‖ ≤ 1
  · have ht : B.j x ∈ closedBall c 1 := by simpa [dist_eq_norm] using hx
    exact ((hD ⟨x,ht,rfl⟩).trans (le_max_right M D)).trans
      (le_mul_of_one_le_right (le_max_of_le_left hM) (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))))
  rw [he x (by intro he';simp [he'] at hx),← show w x = (B.j x-c)⁻¹ from if_neg hx]
  exact (hm x).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))

end
end ZilberPink.RiemannCover.LineProjection
