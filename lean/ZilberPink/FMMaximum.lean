import ZilberPink.FMFiber

/-!
# A maximum over transported Hodge layers

The quotient by polarized energy is scale invariant.
Taking the maximum on the unit sphere therefore suffices.
-/

namespace ZilberPink.Coordinates.Variation

open Set Metric FiniteMonodromy

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {z : X} {p : ℤ}

theorem exists_maximizing_vector (hs : M.Smooth) (hk : M.ClassicallyCompact)
    (hΓ : (V.monodromyGroup z : Set (RationalChange r)).Finite)
    (L : Vec r →L[ℂ] ℂ) {u : Vec r} (hu : u ∈ V.transportedLayer z p) (hn : L u ≠ 0) :
    ∃ (m : ℝ) (v : Vec r), 0 < m ∧ v ∈ V.transportedLayer z p ∧ L v ≠ 0 ∧
      ‖L v‖ ^ 2 = m * energy V.weight p (V.Q z) v ∧
      ∀ t ∈ V.transportedLayer z p, ‖L t‖ ^ 2 ≤ m * energy V.weight p (V.Q z) t := by
  let J := energy V.weight p (V.Q z)
  let S := sphere (0 : Vec r) 1 ∩ V.transportedLayer z p
  let f := fun t => ‖L t‖ ^ 2 / J t
  have hpos (t) (ht : t ∈ S) : 0 < J t := V.transportedLayer_positive ht.2 (by
    intro h
    have he := ht.1
    simp [h] at he)
  have hc : ContinuousOn f S := (L.continuous.norm.pow 2).continuousOn.div
    continuous_energy.continuousOn (fun t ht => (hpos t ht).ne')
  have hS : IsCompact S := (isCompact_sphere _ _).inter_right (V.isClosed_transportedLayer hs hk hΓ p)
  have hnorm (t : Vec r) (ht : t ∈ V.transportedLayer z p) (h₀ : t ≠ 0) :
      ∃ b ∈ S, f b = f t := by
    let c := (‖t‖ : ℂ)⁻¹
    have hn : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr h₀
    have hcn : ‖c‖ = ‖t‖⁻¹ := by simp [c]
    refine ⟨c • t, ⟨?_, V.transportedLayer_smul ht c⟩, ?_⟩
    · simp only [mem_sphere, dist_zero_right, norm_smul, hcn, inv_mul_cancel₀ hn]
    simp only [f, J, map_smul, norm_smul, mul_pow, energy_smul]
    exact mul_div_mul_left _ _ (pow_ne_zero _ (hcn.trans_ne (inv_ne_zero hn)))
  have hu₀ : u ≠ 0 := by intro he; exact hn (he.symm ▸ L.map_zero)
  obtain ⟨b, hb, he⟩ := hnorm u hu hu₀
  obtain ⟨v, hv, hmax⟩ := hS.exists_isMaxOn ⟨b, hb⟩ hc
  have hf : 0 < f u := div_pos (sq_pos_of_pos (norm_pos_iff.mpr hn)) (V.transportedLayer_positive hu hu₀)
  have hm : 0 < f v := hf.trans_le (he.ge.trans (hmax hb))
  have heq : ‖L v‖ ^ 2 = f v * J v := (div_mul_cancel₀ _ (hpos v hv).ne').symm
  refine ⟨f v, v, hm, hv.2, ?_, heq, fun t ht => ?_⟩
  · intro he
    have hh := mul_pos hm (hpos v hv)
    rw [← heq, he, norm_zero] at hh
    norm_num at hh
  by_cases h₀ : t = 0
  · simp [h₀]
  obtain ⟨b, hb, he⟩ := hnorm t ht h₀
  exact (div_le_iff₀ (V.transportedLayer_positive ht h₀)).mp (he.ge.trans (hmax hb))

end ZilberPink.Coordinates.Variation
