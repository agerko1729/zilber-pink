import ZilberPink.AAQBase

/-!
# Polynomial enlargement of the sampling scale

When the marking requires a larger scale, the original
finite set of tests need not exhaust the tests at the
new scale. Every low sequence at the new scale is still
low at the original one.
-/

namespace ZilberPink

open Filter Precision

variable {l : Filter ℕ} {u v : ℕ → ℕ} {d : ℕ}

theorem Subpower.of_power_scale {t : ℕ → ℕ} (h : Subpower l t v) (hd : 0 < d)
    (hv : ∀ᶠ a in l, v a ≤ u a ^ d) : Subpower l t u := by
  intro k
  filter_upwards [h (k*d),hv] with a ha hb
  rw [pow_mul] at ha
  by_contra! hh
  exact (ha.trans hb).not_gt (pow_lt_pow_left₀ hh (Nat.zero_le _) hd.ne')

theorem Precision.LowHeight.of_power_scale {ι : Type} {p : ℕ → MvPolynomial ι ℂ}
    (h : LowHeight l v p) (hd : 0 < d) (hv : ∀ᶠ a in l, v a ≤ u a ^ d) : LowHeight l u p := by
  obtain ⟨e,f,b,he,hf,hb,hr⟩ := h
  exact ⟨e,f,b,he.of_power_scale hd hv,hf.of_power_scale hd hv,hb.of_power_scale hd hv,hr⟩

theorem Precision.Negligible.of_larger_scale {x : ℕ → ℂ} {g : ℝ} (h : Negligible l v g x)
    (hg : 0 ≤ g) (hu : ∀ᶠ a in l, u a ≤ v a) : Negligible l u g x := by
  obtain ⟨r,hr,hh⟩ := h
  refine ⟨r,hr,?_⟩
  filter_upwards [hu,hh] with a ha hb
  exact hb.trans (Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow
    (Nat.cast_nonneg _) (Nat.cast_le.mpr ha) (hg.trans hr.le))))

namespace Coordinates.ProjectiveModel

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {I : Ultrafilter ℕ} {g : ℝ} {j : Fin n} {Z : ℕ → Subvariety X} {b : ℕ → X}

theorem BaseSamples.of_power_scale (h : M.BaseSamples I u g j Z b) (hg : 0 ≤ g)
    (hd : 0 < d) (hv : ∀ᶠ a in (I : Filter ℕ), u a ≤ v a ∧ v a ≤ u a^d) :
    M.BaseSamples I v g j Z b :=
  ⟨h.mem,fun p hp hn => h.test p (hp.of_power_scale hd (hv.mono fun _ ha => ha.2))
    (hn.of_larger_scale hg (hv.mono fun _ ha => ha.1))⟩

end Coordinates.ProjectiveModel
end ZilberPink
