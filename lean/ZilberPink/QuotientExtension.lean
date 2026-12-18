import ZilberPink.QuotientMoments

/-!
# Extending holomorphic functions from quotient subset germs

Normalize the nearby flags, then average a holomorphic
ambient-frame extension over the finite central stabilizer.
The result agrees with the original function on the specified
subset germ. Nearby equivalent frames have the same average,
so it descends to a germ on the whole quotient.
-/

namespace ZilberPink.Coordinates.PolarizedQuotient

open Filter Set
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {Γ : Subgroup (RationalChange r)}
  (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
  (hI : ∀ e ∈ Γ, e.integral)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {A : Set (PolarizedQuotient w a Q Γ)} {x : PolarizedQuotient w a Q Γ}
  {v : PolarizedQuotient w a Q Γ → E}

include hQ hI in
/-- On an arbitrary quotient subset germ, a function passing
the relative test extends holomorphically to the quotient germ.
The group may have nontrivial stabilizers. -/
theorem FrameHolomorphic.exists_extension (hv : FrameHolomorphic A x v) :
    ∃ g : PolarizedQuotient w a Q Γ → E, FrameHolomorphic univ x g ∧
      ∀ᶠ y in 𝓝 x, y ∈ A → g y = v y := by
  classical
  obtain ⟨C, rfl⟩ := Quotient.exists_rep x
  obtain ⟨F, hF, he⟩ := (frameHolomorphic_iff hQ C).mp hv
  obtain ⟨R⟩ := exists_representatives C hQ hI
  let K := flagStabilizer Γ C
  haveI : Finite K := finite_flagStabilizer hQ hI C
  letI := Fintype.ofFinite K
  rw [nhds_subtype] at he
  obtain ⟨U, hU, hu⟩ := mem_comap.mp he
  have hm (e : K) : ∀ᶠ B in 𝓝 C, R.lift e B.val ∈ U := by
    have ht : Tendsto (R.lift e) (𝓝 C.val) (𝓝 C.val) := by
      simpa only [R.center] using (R.analytic e C R.mem).continuousAt.tendsto
    exact (ht.comp (continuous_subtype_val.tendsto C)).eventually hU
  let G := fun B => (Fintype.card K : ℂ)⁻¹ • F B
  have hG : AnalyticAt ℂ G C.val := analyticAt_const.smul hF
  obtain ⟨g, hg, he⟩ := R.analytic_sum hG
  refine ⟨g, hg, ?_⟩
  have hn := (isOpenQuotientMap Γ hQ).isOpenMap.image_mem_nhds
    (inter_mem (R.isOpen.mem_nhds R.mem) (eventually_all.mpr hm))
  filter_upwards [hn] with y hy hA
  obtain ⟨B, ⟨hB, hU⟩, rfl⟩ := hy
  have hf (e : K) : F (R.lift e B.val) = v (mk Γ B) := by
    obtain ⟨T, ht, hq⟩ := R.same e B hB
    rw [← ht]
    exact (hu (a := T) (show T.val ∈ U from ht.symm ▸ hU e) (hq.symm ▸ hA)).trans (congrArg v hq)
  simp only [he B hB, G, hf, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

include hQ hI in
theorem frameHolomorphic_iff_extension :
    FrameHolomorphic A x v ↔ ∃ g : PolarizedQuotient w a Q Γ → E,
      FrameHolomorphic univ x g ∧ ∀ᶠ y in 𝓝 x, y ∈ A → g y = v y := by
  refine ⟨FrameHolomorphic.exists_extension hQ hI, ?_⟩
  rintro ⟨g, ⟨C, rfl, F, hf, he⟩, hg⟩
  refine ⟨C, rfl, F, hf, ?_⟩
  filter_upwards [he, ((isOpenQuotientMap Γ hQ).continuous.tendsto C).eventually hg] with B he hg hA
  exact (he (mem_univ _)).trans (hg hA)

end ZilberPink.Coordinates.PolarizedQuotient
