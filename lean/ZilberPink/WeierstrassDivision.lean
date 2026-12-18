import ZilberPink.AnalyticBoundary
import ZilberPink.WeierstrassDefs

/-!
# Division by a varying monic polynomial

On a sufficiently small circle the central polynomial is invertible,
so nearby polynomials are invertible in the Banach algebra of
continuous functions there. Divide the boundary values in this
algebra. Cauchy's formula and polynomial division of the kernel
give the analytic quotient and remainder.
-/

namespace ZilberPink.Coordinates.Weierstrass

open Filter
open scoped Topology

noncomputable section

variable {A E : Type} [NormedCommRing A] [NormedAlgebra ℂ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ}

private theorem monic_succ (c : Vec (m + 1)) (z : ℂ) :
    monic c z = c 0 + z * monic (Fin.tail c) z := by
  rw [monic, lower_succ, monic, pow_succ']
  ring

private def value (w : A) : {m : ℕ} → Vec m → A
  | 0, _ => 1
  | _ + 1, c => c 0 • 1 + w * value w (Fin.tail c)

private theorem value_zero (w : A) : value w (0 : Vec m) = w ^ m := by
  induction m with
  | zero => simp [value]
  | succ m ih =>
    change (0 : ℂ) • (1 : A) + w * value w (0 : Vec m) = w ^ (m + 1)
    rw [zero_smul, zero_add, ih, pow_succ']

private theorem analytic_value (w : A) {c : E → Vec m} (hc : AnalyticAt ℂ c 0) :
    AnalyticAt ℂ (fun t => value w (c t)) 0 := by
  induction m with
  | zero => exact analyticAt_const
  | succ m ih =>
    have ht : AnalyticAt ℂ (fun t => Fin.tail (c t)) 0 :=
      analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp hc i.succ
    exact ((analyticAt_pi_iff.mp hc 0).smul analyticAt_const).add (analyticAt_const.mul (ih ht))

/-- The identity `w * u = z • u + 1` for the Cauchy kernel converts
the monic polynomial in `w` to the same polynomial in `z`, with a
correction of lower degree. -/
private theorem kernel_remainder (w : A) (L : A →L[ℂ] ℂ)
    {v : E → A} (hv : AnalyticAt ℂ v 0) {c : E → Vec m} (hc : AnalyticAt ℂ c 0) :
    ∃ R : E → Vec m, AnalyticAt ℂ R 0 ∧ ∀ t (z : ℂ) (u : A), w * u = z • u + 1 →
      L (v t * value w (c t) * u) = lower (R t) z + monic (c t) z * L (v t * u) := by
  induction m with
  | zero =>
    exact ⟨fun _ => 0, analyticAt_const, fun t z u _ => by simp [value, lower, monic]⟩
  | succ m ih =>
    let b := fun t => Fin.tail (c t)
    have hb : AnalyticAt ℂ b 0 := analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp hc i.succ
    obtain ⟨R, hR, he⟩ := ih hb
    let g := fun t => L (v t * value w (b t))
    have hg : AnalyticAt ℂ g 0 := (L.analyticAt _).comp (hv.mul (analytic_value w hb))
    refine ⟨fun t => Fin.cons (g t) (R t), ?_, ?_⟩
    · exact analyticAt_pi_iff.mpr (Fin.cases hg (analyticAt_pi_iff.mp hR))
    intro t z u hu
    have h : v t * value w (c t) * u =
        c t 0 • (v t * u) + (z • (v t * value w (b t) * u) + v t * value w (b t)) := by
      change v t * (c t 0 • 1 + w * value w (b t)) * u = _
      calc
        _ = c t 0 • (v t * u) + v t * value w (b t) * (w * u) := by
          simp only [Algebra.smul_def]; ring
        _ = _ := by rw [hu, mul_add, mul_smul_comm, mul_one]
    rw [h, map_add, map_add, map_smul, map_smul, he t z u hu, lower_succ, monic_succ]
    simp only [Fin.cons_zero, Fin.tail_cons, smul_eq_mul, b, g]
    ring

/-- Divide an arbitrary analytic germ by a monic polynomial in its
last variable, with lower coefficients varying near zero. The quotient
and the coefficients of the remainder are jointly analytic. -/
theorem division {d m : ℕ} {f : Vec d × ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ (R : Vec d × Vec m → Vec m) (U : (Vec d × Vec m) × ℂ → ℂ),
      AnalyticAt ℂ R 0 ∧ AnalyticAt ℂ U 0 ∧
      ∀ᶠ p in 𝓝 0, f (p.1.1, p.2) = lower (R p.1) p.2 + monic p.1.2 p.2 * U p := by
  obtain ⟨r, hr, H, hH, he⟩ := exists_boundary hf
  let w := coordinate r
  let L := cauchyIntegral hr.le
  let P := fun t : Vec d × Vec m => value w t.2
  have ha : AnalyticAt ℂ P 0 := analytic_value w analyticAt_snd
  have h₀ : IsUnit (P 0) := by
    change IsUnit (value w (0 : Vec m))
    rw [value_zero]
    exact (isUnit_coordinate hr).pow m
  let v := fun t : Vec d × Vec m => H t.1 * Ring.inverse (P t)
  have hv : AnalyticAt ℂ v 0 := (hH.comp_of_eq analyticAt_fst rfl).mul
    ((analyticOnNhd_inverse (P 0) h₀).comp ha)
  obtain ⟨R, hR, hrel⟩ := kernel_remainder w L hv (c := Prod.snd) analyticAt_snd
  let D := fun z : ℂ => w - z • 1
  have hD : AnalyticAt ℂ D 0 := analyticAt_const.sub (analyticAt_id.smul analyticAt_const)
  have hd : IsUnit (D 0) := isUnit_coordinate_sub (by simpa using hr)
  let u := fun z => Ring.inverse (D z)
  have hu : AnalyticAt ℂ u 0 := (analyticOnNhd_inverse (D 0) hd).comp hD
  let U := fun p : (Vec d × Vec m) × ℂ => L (v p.1 * u p.2)
  have hU : AnalyticAt ℂ U 0 := (L.analyticAt _).comp
    ((hv.comp_of_eq analyticAt_fst rfl).mul (hu.comp_of_eq analyticAt_snd rfl))
  refine ⟨R, U, hR, hU, ?_⟩
  have hi : ∀ᶠ p : (Vec d × Vec m) × ℂ in 𝓝 0, IsUnit (P p.1) :=
    (continuous_fst.tendsto (0 : (Vec d × Vec m) × ℂ)).eventually
      (ha.continuousAt (Units.isOpen.mem_nhds h₀))
  filter_upwards [hi, Metric.ball_mem_nhds 0 hr] with p hp hb
  rw [Metric.mem_ball, dist_zero_right] at hb
  have ht := (norm_fst_le p.1).trans_lt ((norm_fst_le p).trans_lt hb)
  have hz := (norm_snd_le p).trans_lt hb
  have hP : v p.1 * value w p.1.2 = H p.1.1 := by
    change H p.1.1 * Ring.inverse (P p.1) * P p.1 = _
    rw [mul_assoc, Ring.inverse_mul_cancel _ hp, mul_one]
  have hu' : w * u p.2 = p.2 • u p.2 + 1 := by
    have h : (w - p.2 • 1) * u p.2 = 1 := Ring.mul_inverse_cancel _ (isUnit_coordinate_sub hz)
    rw [sub_mul, smul_mul_assoc, one_mul] at h
    exact sub_eq_iff_eq_add'.mp h
  rw [he _ _ ht.le hz, ← hP]
  exact hrel p.1 p.2 (u p.2) hu'

end
end ZilberPink.Coordinates.Weierstrass
