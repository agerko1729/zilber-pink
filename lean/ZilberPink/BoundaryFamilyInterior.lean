import ZilberPink.BoundaryFamilyBranch
import ZilberPink.BoundaryPositivityOpen

/-! Compact interior stability in every continuation of a marked frame. -/

namespace ZilberPink.Fuchsian.BoundaryFamily

open Matrix Filter Set Infinitesimal Coordinates PeriodSymmetry BoundaryPositivity
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : E} {z : ℂ}

namespace Data

def Polar (H : Data E r) (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
    (F : E × ℂ → Mat r) (y : E) (z : ℂ) : Prop :=
  ∀ M, H.reaches y z M → M⁻¹ * F (y,z) ∈ polarizedFrames w a Q

def Admissible (H : Data E r) (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
    (F : E × ℂ → Mat r) (y : E) : Prop :=
  Returns (H.D y) (H.coeff y) H.x (H.L y) (isometries Q) ∧
    ∀ z M, H.reaches y z M → Isotropic w a Q (M⁻¹ * F (y,z))

variable {H : Data E r} {F : E × ℂ → Mat r} {M : Mat r}

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem Admissible.polar (h : H.Admissible w a Q F s) (ha : AnalyticOnNhd ℂ (H.coeff s) (H.D s))
    (hm : H.reaches s z M) (hp : M⁻¹ * F (s,z) ∈ polarizedFrames w a Q) : H.Polar w a Q F s z := by
  intro N hn
  obtain ⟨e,he,rfl⟩ := h.1.change ha hm hn
  rw [Matrix.mul_inv_rev,mul_assoc,Matrix.inv_eq_right_inv e.lv,← RationalChange.inv_l]
  exact (e⁻¹).mul_mem_polarizedFrames ((isometries Q).inv_mem he) hp

theorem Regular.interior (h : H.Regular s) (hf : ContinuousAt F (s,z))
    (hm : H.reaches s z M) (hp : M⁻¹ * F (s,z) ∈ polarizedFrames w a Q) :
    ∀ᶠ t in 𝓝 (s,z), H.Admissible w a Q F t.1 → H.Polar w a Q F t.1 t.2 := by
  obtain ⟨U,hU,he,hu⟩ := h.branch hm
  have hd : (U (s,z)).det ≠ 0 := he.symm ▸ hm.det h.fibers.self_of_nhds.1 h.det
  have hg := (analytic_inv_family hU hd).continuousAt.mul hf
  have ht : Tendsto (fun t => (U t)⁻¹ * F t) (𝓝 (s,z)) (𝓝 (M⁻¹ * F (s,z))) := by
    simpa only [he,Pi.mul_apply] using hg.tendsto
  filter_upwards [ht.eventually (eventually_polarized hp),hu,(continuous_fst.tendsto (s,z)).eventually h.fibers]
    with t ht hu ha hi
  exact hi.polar ha.1 hu (ht (hi.2 _ _ hu))

theorem Regular.compact (h : H.Regular s) [PathConnectedSpace (H.D s)] {K : Set ℂ}
    (hc : IsCompact K) (hk : K ⊆ H.D s) (hf : ∀ z ∈ K, ContinuousAt F (s,z))
    (hp : ∀ z ∈ K, H.Polar w a Q F s z) :
    ∀ᶠ y in 𝓝 s, ∀ z ∈ K, H.Admissible w a Q F y → H.Polar w a Q F y z := by
  apply hc.eventually_forall_of_forall_eventually
  intro z hz
  let γ := PathConnectedSpace.somePath (⟨H.x,h.mem⟩ : H.D s) ⟨z,hk hz⟩
  have hu := reach_move h.fibers.self_of_nhds.1 γ (H.L s)
  exact h.interior (hf z hz) hu (hp z hz _ hu)

end Data
end
end ZilberPink.Fuchsian.BoundaryFamily
