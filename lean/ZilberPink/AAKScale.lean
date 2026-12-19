import ZilberPink.ZLBase
import ZilberPink.AAKBound

/-!
# A radius between two thresholds

The perturbation is negligible at the first threshold, so
base separation persists. Its reciprocal and the differential
penalty are moderate at the second threshold.
-/

namespace ZilberPink

open Filter Precision Coordinates
open scoped Topology
noncomputable section

namespace Sampling

variable {l : Filter ℕ} {u : ℕ → ℕ} {g h : ℝ}

def sampleRadius (u : ℕ) (g : ℝ) := Real.exp (-((u : ℝ)^g))

theorem negligible_sampleRadius (hh : h < g) :
    Negligible l u h (fun a => (sampleRadius (u a) g : ℂ)) := by
  refine ⟨g,hh,.of_forall fun _ => ?_⟩
  simp only [sampleRadius,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),le_refl]

theorem moderate_inv_sampleRadius (hu : Tendsto u l atTop) :
    Moderate l u g (fun a => (sampleRadius (u a) g : ℂ)⁻¹) := by
  intro r hr
  filter_upwards [hu.eventually (eventually_ge_atTop 1)] with a ha
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,sampleRadius,abs_of_pos (Real.exp_pos _),Real.exp_neg,inv_inv,
    Real.exp_le_exp]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ha) hr.le

theorem moderate_of_limit {f : ℕ → ℂ} {x : ℂ} (hu : 0 ≤ g ∧ Tendsto u l atTop)
    (h : Tendsto f l (𝓝 x)) : Moderate l u g f := by
  apply (moderate_const hu (↑(‖x‖+1) : ℂ)).of_norm_le
  filter_upwards [h.norm.eventually (gt_mem_nhds (lt_add_one ‖x‖))] with _ ha
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact ha.le

theorem negligible_of_penalty {f d : ℕ → ℂ} {m n : ℕ} (hu : 0 ≤ g ∧ Tendsto u l atTop)
    (hg : ((5*(2+m) : ℕ) : ℝ) ≤ g)
    (hd : ∀ᶠ a in l, ‖d a‖^2 ≤ 4 * ‖f a‖ * (n / penalty m (u a) (sampleRadius (u a) g)))
    (hf : Negligible l u g f) : Negligible l u g d := by
  let p := fun a => penalty m (u a) (sampleRadius (u a) g)
  have hp (a) : 0 < p a := penalty_pos _ _ (Real.exp_pos _)
  have hi : Moderate l u g (fun a => (p a : ℂ)⁻¹) :=
    moderate_inv_penalty hu hg (moderate_inv_sampleRadius hu.2)
  apply Negligible.of_pow hu (k := 2)
  apply (((moderate_const hu 4).mul_negligible hu hf).mul_moderate hu ((moderate_const hu n).mul hu hi)).of_norm_le
  filter_upwards [hd] with a h
  rw [norm_pow,norm_mul,norm_mul,norm_mul,norm_inv,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (hp a)]
  simpa [div_eq_mul_inv] using h

end Sampling

namespace Coordinates.ProjectiveModel

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g h : ℝ} {j : Fin n} {Z : ℕ → Subvariety X} {b y : ℕ → X}

theorem BaseSamples.move (hb : M.BaseSamples L u h j Z b) (hu : 0 ≤ h ∧ Tendsto u (L : Filter ℕ) atTop)
    (hg : h ≤ g) (hm : ∀ i, Moderate L u h (fun a => M.chart j (b a) i))
    (hy : ∀ᶠ a in (L : Filter ℕ), y a ∈ (Z a : Set X) ∧ M.rep (y a) j ≠ 0)
    (he : ∀ i, Negligible L u h (fun a => M.chart j (b a) i - M.chart j (y a) i)) :
    M.BaseSamples L u g j Z y := by
  refine ⟨hy,fun q hq hn => hb.test q hq ?_⟩
  obtain ⟨r,hr,hr'⟩ := hn
  have hh : Negligible L u h (fun a => MvPolynomial.eval (M.chart j (y a)) (q a)) := ⟨r,hg.trans_lt hr,hr'⟩
  simpa only [sub_add_cancel] using ((hq.eval hu hm he).2.add hu hh)

end Coordinates.ProjectiveModel
end
end ZilberPink
