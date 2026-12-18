import ZilberPink.FlagOrbitDerivative

namespace ZilberPink.Coordinates.RationalGroup

open Tensor

variable {r : ℕ} {G : Set (Mat r)} {w : ℤ} {a : Fin r → ℤ} {B C R T : Mat r}
    {Q Q' : Matrix (Fin r) (Fin r) ℚ}

private theorem lower_gauge_mem_of_balanced (D : LineDetector G) (hB : B.det ≠ 0)
    (hb : Balanced w a B D.v) (hR : R.det ≠ 0) (hlow : ∀ i j, a j ≤ a i → R i j = (1 : Mat r) i j)
    (hC : C.det ≠ 0) (hc : Balanced w a C D.v) (he : ∀ p, step a (B * R⁻¹) p = step a C p) :
    B * R * B⁻¹ ∈ G := by
  have huB := isUnit_iff_ne_zero.mpr hB
  have huR := isUnit_iff_ne_zero.mpr hR
  have hu : (B * R * B⁻¹).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero hB hR) (B.isUnit_nonsing_inv_det huB).ne_zero
  have hd : (B * R⁻¹).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hB (R.isUnit_nonsing_inv_det huR).ne_zero
  have hx := vanishing_below_of_step_le hC hd (fun p => (he p).ge) (fun s hs => hc s hs.ne)
  rw [Matrix.mul_inv_rev, R.nonsing_inv_nonsing_inv huR, rho_mul, ← Matrix.mulVec_mulVec] at hx
  exact D.lower_gauge_mem hB hu hlow hb hx

variable (hG : RationalGroup G) (hB : Polarized w a Q B) (hTor : hodgeTorus w a B ⊆ G)
    (hR : R.det ≠ 0) (hlow : ∀ i j, a j ≤ a i → R i j = (1 : Mat r) i j)

include hG hB hTor hR hlow

/-- Both polarized splittings have their Hodge tori in the group.
The gauge matching their flags then belongs to the group in the original marking. -/
theorem lower_gauge_mem_of_torus (hC : Polarized w a Q' C) (hT' : hodgeTorus w a C ⊆ G)
    (he : ∀ p, step a (B * R⁻¹) p = step a C p) :
    B * R * B⁻¹ ∈ G := by
  obtain ⟨D⟩ := exists_lineDetector hG
  exact lower_gauge_mem_of_balanced D hB.basis (D.balanced_of_torus hB hTor) hR hlow
    hC.basis (D.balanced_of_torus hC hT') he

theorem lower_gauge_mem_of_orbit (hT : T ∈ G)
    (he : ∀ p, step a (B * R⁻¹) p = step a (T * B) p) :
    B * R * B⁻¹ ∈ G := by
  obtain ⟨D⟩ := exists_lineDetector hG
  have hd : (T * B).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero (hG.det_ne hT) hB.basis
  have hb := D.balanced_of_torus hB hTor
  exact lower_gauge_mem_of_balanced D hB.basis hb hR hlow hd (D.balanced_mul hG hT hb) he

/-- In lowering coordinates, flag orbit membership is exactly
membership of the conjugated gauge in the group. -/
theorem lower_gauge_mem_iff_orbit :
    B * R * B⁻¹ ∈ G ↔ ∃ T ∈ G, ∀ p, step a (B * R⁻¹) p = step a (T * B) p := by
  constructor
  · intro h
    have hu := isUnit_iff_ne_zero.mpr hB.basis
    refine ⟨_, hG.inv_mem h, fun p => ?_⟩
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, B.nonsing_inv_nonsing_inv hu,
      mul_assoc, mul_assoc, B.nonsing_inv_mul hu, mul_one]
  · rintro ⟨T, ht, he⟩
    exact hG.lower_gauge_mem_of_orbit hB hTor hR hlow ht he

end ZilberPink.Coordinates.RationalGroup

namespace ZilberPink.Coordinates.Variation

open Filter Tensor
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {i : X} {g : Vec d → X} {G : Set (Mat r)} {F : Vec d → Mat r}

/-- A filtration frame with nearby Hodge tori in one rational
group has a holomorphic lower gauge in the central splitting basis. -/
theorem exists_lower_gauge (hg : M.Plot g) (hi : g 0 ∈ V.patch i)
    (hF : HorizontalFrame V.label (V.H i ∘ g) F) (hG : RationalGroup G)
    (hT : ∀ᶠ t in 𝓝 0, hodgeTorus V.weight V.label (V.H i (g t)) ⊆ G) :
    let B := V.H i (g 0)
    ∃ R : Vec d → Mat r, (∀ j k, AnalyticAt ℂ (fun t => R t j k) 0) ∧ R 0 = 1 ∧
      ∀ᶠ t in 𝓝 0, (R t).det ≠ 0 ∧ (∀ j k, V.label k ≤ V.label j → R t j k = (1 : Mat r) j k) ∧
        B * R t * B⁻¹ ∈ G ∧ ∀ p, step V.label (F t) p = step V.label (B * (R t)⁻¹) p := by
  obtain ⟨D⟩ := exists_lineDetector hG
  have hB := V.polarized i _ hi
  have h₀ := hF.flags.self_of_nhds
  apply D.exists_lower_gauge hG hB.basis hF.analytic h₀.1 h₀.2 (D.balanced_of_torus hB hT.self_of_nhds)
  filter_upwards [hg.eventually_of_near (V.openPatch i _ hi), hF.flags, hT] with t ht hf h
  have hp := V.polarized i _ ht
  exact (weight_zero_iff_filtered hp D.integral.real hf.1 hf.2).mp (D.balanced_of_torus hp h)

/-- A plot admits this gauge without choosing a holomorphic frame
in advance. The pointwise Hodge splitting need not be holomorphic. -/
theorem exists_plot_gauge (hg : M.Plot g) (hi : g 0 ∈ V.patch i) (hG : RationalGroup G)
    (hT : ∀ᶠ t in 𝓝 0, hodgeTorus V.weight V.label (V.H i (g t)) ⊆ G) :
    let B := V.H i (g 0)
    ∃ R : Vec d → Mat r, (∀ j k, AnalyticAt ℂ (fun t => R t j k) 0) ∧ R 0 = 1 ∧
      ∀ᶠ t in 𝓝 0, (R t).det ≠ 0 ∧ (∀ j k, V.label k ≤ V.label j → R t j k = (1 : Mat r) j k) ∧
        B * R t * B⁻¹ ∈ G ∧ ∀ p, step V.label (V.H i (g t)) p = step V.label (B * (R t)⁻¹) p := by
  obtain ⟨F, hF⟩ := V.transversality i d g hg (hg.eventually_of_near (V.openPatch i _ hi))
  obtain ⟨R, hR, h₀, hm⟩ := V.exists_lower_gauge hg hi hF hG hT
  refine ⟨R, hR, h₀, ?_⟩
  filter_upwards [hm, hF.flags] with t ht hf
  exact ⟨ht.1, ht.2.1, ht.2.2.1, fun p => (hf.2 p).symm.trans (ht.2.2.2 p)⟩

end ZilberPink.Coordinates.Variation
