import ZilberPink.JointCuspPencils

/-!
# Hodge norm comparison along a segment in a convex chart

Translate the two endpoints by a small multiple of their difference.
If all such translates stay in the domain, the same holds throughout
the segment. Subdivide into disks of uniform relative radius.
-/

namespace ZilberPink.Coordinates.JointCusp

open Filter Set DiskMetric PuncturedLine WeightEstimate
open scoped Topology

variable {k d r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : Vec k × Vec d → Mat r} {T : Fin k → Mat r}

private theorem tube {x y : Vec k × Vec d} {z : ℂ}
    (hx : x + z • (y-x) ∈ region k d) (hy : y + z • (y-x) ∈ region k d)
    {t : ℝ} (ht : t ∈ Icc 0 1) : x + ((t:ℂ)+z) • (y-x) ∈ region k d := by
  have h : Convex ℝ (region k d) := (HalfplaneProduct.convex_upper _).prod (convex_ball _ _)
  have hm := h.lineMap_mem hx hy ht
  rw [AffineMap.lineMap_apply_module',add_sub_add_right_eq_sub] at hm
  rw [add_smul,show (t:ℂ) • (y-x) = t • (y-x) from rfl]
  convert hm using 1
  abel

private theorem iterate {n : ℕ} (hn : 0 < (n:ℝ)) (f : ℂ → ℝ)
    (hc : ∀ j ≤ n, f (((j:ℝ)/n:ℝ) + ((n:ℝ)⁻¹:ℝ)) ≤ (5/4)*f ((j:ℝ)/n:ℝ)) :
    f 1 ≤ (5/4)^n * f 0 := by
  have h (j : ℕ) (hj : j ≤ n) : f ((j:ℝ)/n:ℝ) ≤ (5/4)^j * f 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      simp only [Nat.cast_add,Nat.cast_one,add_div,one_div,Complex.ofReal_add,pow_succ',mul_assoc]
      exact (hc j (by omega)).trans (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num))
  simpa only [div_self hn.ne',Complex.ofReal_one] using h n le_rfl

theorem Pencils.compare_tube (h : Pencils w a Q H T) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : Vec k × Vec d,
      (∀ z : ℂ, ‖z‖ ≤ ε → x + z • (y-x) ∈ region k d ∧ y + z • (y-x) ∈ region k d) →
      ∀ v, star v = v → sq w a Q (H y) v ≤ C * sq w a Q (H x) v := by
  obtain ⟨L,hL,hb⟩ := exists_disk_bound w a
  obtain ⟨n,hn⟩ := exists_nat_gt (L/ε)
  have hn' : 0 < (n:ℝ) := (div_pos (by linarith only [hL]) hε).trans hn
  have hl : L * (n:ℝ)⁻¹ ≤ ε := by rw [← div_eq_mul_inv,div_le_iff₀ hn']; nlinarith only [(div_lt_iff₀ hε).mp hn]
  refine ⟨(5/4)^n,by positivity,fun x y hT v hv => ?_⟩
  let f := fun (j : ℕ) (z : ℂ) => x + (((j:ℝ)/(n:ℝ):ℝ) + z) • (y-x)
  have hf (j : ℕ) (z : ℂ) : AnalyticAt ℂ (f j) z := analyticAt_const.add
    ((analyticAt_const.add analyticAt_id).smul analyticAt_const)
  have hc (j : ℕ) (hj : j ≤ n) : Controlled w a Q (H ∘ f j) (n:ℝ)⁻¹ := by
    apply hb _ _ _ (inv_pos.mpr hn')
    intro z hz
    obtain ⟨hx,hy⟩ := hT z (hz.trans hl)
    have hu : f j z ∈ region k d := tube hx hy ⟨by positivity,(div_le_one hn').mpr (Nat.cast_le.mpr hj)⟩
    filter_upwards [(hf j z).continuousAt.eventually (isOpen_region.mem_nhds hu)] with t ht
    exact (h.marked _ ht).curve (hf j t)
  let u := fun z : ℂ => sq w a Q (H (x + z • (y-x))) v
  have he := iterate hn' u (by
    intro j hj
    have hh := hc j hj ((n:ℝ)⁻¹:ℝ) (by simp) v hv
    simpa only [Function.comp_apply,f,u,add_zero] using hh)
  simpa only [u,zero_smul,one_smul,add_zero,add_sub_cancel] using he

end ZilberPink.Coordinates.JointCusp
