import ZilberPink.SchneiderScaled
import ZilberPink.BoundaryMatch.CuspGap
import ZilberPink.BoundaryMatch.DoublePole

/-!
# Separation at a quadratic limiting period

A nonzero integer quadratic either has a lattice gap at the center
or has a simple zero there. At a zero we divide by the displacement
before passing to the invariant, allowing ramification of order e.
-/

namespace ZilberPink.Legendre.CM.TwoPoles

open Filter Ordinary Coordinates.UpperCharts
open scoped Topology
open private region region_open region_large lattice_gap power_bound from ZilberPink.PlaneCurves.Separation
open private obstruction from ZilberPink.BoundaryMatch.CuspGap

noncomputable section

/-- A CM lift where the invariant vanishes to order at least e after centering. -/
def Ramified (b : ℂ) (e : ℕ) : Prop :=
  ∃ u : ℂ, 0 < u.im ∧ QuadraticSlope u ∧ Andre.j u = b ∧
    ∃ C : ℝ, ∀ᶠ p in 𝓝 u, ‖Andre.j p - b‖ ≤ C * ‖p-u‖^e

theorem Ramified.singular {b : ℂ} {e : ℕ} (h : Ramified b e) : b ∈ Andre.singular := by
  obtain ⟨u, hu, hq, he, _⟩ := h
  exact ⟨u, ⟨hu, hq⟩, he⟩

theorem ramified_one {b : ℂ} (h : b ∈ Andre.singular) : Ramified b 1 := by
  obtain ⟨u, ⟨hu, hq⟩, rfl⟩ := h
  have hf : AnalyticAt ℂ Andre.j u := (Delta.modular_J.analytic u hu).add analyticAt_const
  obtain ⟨C, hC⟩ := hf.differentiableAt.isBigO_sub.bound
  exact ⟨u, hu, hq, rfl, C, by simpa only [pow_one] using hC⟩

private def quad (a b c : ℤ) (p : ℂ) : ℂ := (a:ℂ)*p^2 + b*p + c

private theorem quad_lattice {u : ℂ} (hu : 0 < u.im) (hq : QuadraticSlope u) :
    ∃ L : ℝ, 0 < L ∧ ∀ a b c, quad a b c u ≠ 0 → 1 ≤ L * ‖quad a b c u‖ := by
  obtain ⟨D, i, j, hD, he, _⟩ := integral_quadratic hu hq
  have hD' : (D:ℂ) ≠ 0 := Int.cast_ne_zero.mpr hD.ne'
  let r := min 1 u.im
  have hr : 0 < r := lt_min zero_lt_one hu
  refine ⟨‖(D:ℂ)‖/r, div_pos (norm_pos_iff.mpr hD') hr, fun a b c hn => ?_⟩
  have hh : (D:ℂ) * quad a b c u = (↑(a*i+D*b):ℂ)*u + ↑(a*j+D*c) := by
    unfold quad
    push_cast
    linear_combination (a:ℂ)*he
  rw [div_mul_eq_mul_div, one_le_div₀ hr, ←norm_mul, hh]
  exact lattice_gap hu _ _ (hh.symm.trans_ne (mul_ne_zero hD' hn))

private theorem quad_zero {u p : ℂ} (hu : 0 < u.im) (hp : 0 < p.im) {a b c : ℤ}
    (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) (he : quad a b c u = 0) :
    u.im * ‖u-p‖ ≤ ‖quad a b c p‖ := by
  have ha : a ≠ 0 := by
    intro h
    have hi := congrArg Complex.im he
    simp [quad, h, Complex.mul_im, hu.ne'] at hi
    simp [quad, h, hi] at he
    simp [h, hi, he] at hn
  have hf : quad a b c p = ((a:ℂ)*(p+u) + b)*(p-u) := by
    unfold quad at *
    linear_combination he
  rw [hf, norm_mul, norm_sub_rev u p]
  refine mul_le_mul_of_nonneg_right (?_ : u.im ≤ ‖(a:ℂ)*(p+u) + b‖) (norm_nonneg _)
  have h₁ : (1:ℝ) ≤ |(a:ℝ)| := by exact_mod_cast Int.one_le_abs ha
  calc
    _ ≤ |(a:ℝ)| * (p.im+u.im) := (le_add_of_nonneg_left hp.le).trans
      (le_mul_of_one_le_left (by positivity) h₁)
    _ ≤ _ := by simpa [Complex.mul_im, abs_mul, abs_of_pos (add_pos hp hu)] using
      Complex.abs_im_le_norm ((a:ℂ)*(p+u)+b)

private theorem quad_step {T : ℝ} (hT : 1 ≤ T) {p u : ℂ} (hp : p ∈ region T)
    (hu : u ∈ region T) {A d : ℝ} (hA : 0 ≤ A) (hd : d ≤ 1) {a b c : ℤ}
    (ha : |(a:ℝ)| ≤ A) (he : ‖quad a b c p‖ ≤ A*d) :
    ‖quad a b c u‖ ≤ (1+3*T)*A*max d ‖u-p‖ := by
  let s : ℝ := 2*a*p.re + b
  have hp' : 0 < p.im := pos_of_mul_pos_left (zero_lt_one.trans hp.2) (by positivity)
  have hi : s*p.im = (quad a b c p).im := by
    simp [quad, s, pow_two, Complex.mul_im, Complex.mul_re]; ring
  have hs : |s| ≤ A*T := by
    calc
      _ ≤ |s| *(p.im*T) := le_mul_of_one_le_right (abs_nonneg s) hp.2.le
      _ = |(quad a b c p).im| * T := by rw [←hi, abs_mul, abs_of_pos hp', mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((Complex.abs_im_le_norm _).trans (he.trans (mul_le_of_le_one_right hA hd))) (by positivity)
  have hf : (s:ℂ) = (a:ℂ)*(p+star p) + b := by
    apply Complex.ext <;> simp [s, Complex.mul_re, Complex.mul_im]
    ring
  have hq : quad a b c u = quad a b c p + ((a:ℂ)*(u-star p) + s)*(u-p) := by
    rw [hf]
    unfold quad
    ring
  have hv : ‖u-star p‖ ≤ 2*T := by
    rw [two_mul]
    exact (norm_sub_le ..).trans (add_le_add hu.1.le (by simpa using hp.1.le))
  have hw : ‖(a:ℂ)*(u-star p) + s‖ ≤ 3*T*A := by
    apply (norm_add_le ..).trans
    rw [norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs]
    linarith only [mul_le_mul ha hv (norm_nonneg _) hA, hs]
  rw [hq]
  apply (norm_add_le ..).trans
  rw [norm_mul, add_mul, add_mul, one_mul]
  exact add_le_add (he.trans (mul_le_mul_of_nonneg_left (le_max_left ..) hA))
    (mul_le_mul hw (le_max_right ..) (norm_nonneg _) (by positivity))

/-- A pole at two invariants and contact with a CM value at the third.
The exponents allow the invariant to be ramified at its lift. -/
theorem contact_gap {b : ℂ} {e : ℕ} (_he : 0 < e) (hb : Ramified b e)
    {m n : ℕ} (_hm : 0 < m) (hn : 0 < n) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {x y z : ℂ} {M N : ℕ}, x ≠ 0 → y ≠ 0 → z ≠ b → 0 < M → 0 < N →
      Correspondence M z x → Correspondence N z y → ¬Correspondence (m*n) x y →
      1 ≤ cost C (max M N) * max (max ‖x⁻¹^e/(z-b)‖ ‖y⁻¹^e/(z-b)‖)
        (max ‖z-b‖ ‖(y^n/x^m-1)^e/(z-b)‖) := by
  obtain ⟨u, hu, hq, eu, V, hV⟩ := hb
  obtain ⟨T, hT, huT⟩ := ((eventually_ge_atTop (1:ℝ)).and (region_large hu)).exists
  obtain ⟨k, U, hU, hlift⟩ := j_lift hu
  rw [eu] at hlift
  obtain ⟨r, hr, hl⟩ := Metric.eventually_nhds_iff.mp
    (hlift _ (Filter.inter_mem ((region_open T).mem_nhds huT) hV))
  obtain ⟨δ, K, hδ, hK, hcusp⟩ := cusp_log m n
  obtain ⟨B, hB⟩ := obstruction m n hn hT hK
  obtain ⟨L, hL, hgap⟩ := quad_lattice hu hq
  let R := min r (min 1 δ)
  have hR : 0 < R := lt_min hr (lt_min zero_lt_one hδ)
  let F := max (max (max U V) (max R⁻¹ (R^e)⁻¹)) (max (L*(1+3*T)) u.im⁻¹)
  let A := (|B|+2) + (|F|+2)
  have hA : 1 ≤ A := by unfold A; linarith [abs_nonneg B, abs_nonneg F]
  let C := (↑(2*(e+k)+1):ℝ)*A
  refine ⟨C, one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (by omega)) hA, ?_⟩
  intro x y z M N hx hy hz hM hN hm' hn' hxy
  let H := max M N
  have hH : 0 < H := hM.trans_le (le_max_left ..)
  let W := cost A H
  have hW : 1 ≤ W := one_le_cost (zero_le_one.trans hA) H
  have hW' : 0 < W := zero_lt_one.trans_le hW
  have hC : cost C H = W^(2*(e+k)+1) := cost_mul _ _ _
  have hWC : W ≤ cost C H := by rw [hC]; exact le_self_pow₀ hW (by omega)
  have hbig : B*(H:ℝ)^2 ≤ W := by
    unfold W A
    rw [cost_add]
    exact (square_le_cost B hH).trans
      (le_mul_of_one_le_right (cost_pos _ _).le (one_le_cost (by positivity) H))
  have hF : F ≤ W := by
    unfold W A
    rw [cost_add]
    exact (const_le_cost F hH).trans
      (le_mul_of_one_le_left (cost_pos _ _).le (one_le_cost (by positivity) H))
  simp only [F, max_le_iff] at hF
  obtain ⟨⟨⟨hUW, hVW⟩, hsmall, hpow⟩, hLW, huW⟩ := hF
  let d := max (max ‖x⁻¹‖ ‖y⁻¹‖) ‖y^n/x^m-1‖
  let S := max (max ‖x⁻¹^e/(z-b)‖ ‖y⁻¹^e/(z-b)‖) (max ‖z-b‖ ‖(y^n/x^m-1)^e/(z-b)‖)
  have hd : 0 ≤ d := by unfold d; positivity
  have hz' : 0 < ‖z-b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hS : ‖z-b‖ ≤ S := (le_max_left ..).trans (le_max_right ..)
  have hS' : 0 ≤ S := hz'.le.trans hS
  have he : d^e ≤ S * ‖z-b‖ := by
    have hv (v : ℂ) (h : ‖v^e/(z-b)‖ ≤ S) : ‖v‖^e ≤ S * ‖z-b‖ := by
      rwa [norm_div, norm_pow, div_le_iff₀ hz'] at h
    unfold d
    rcases max_choice (max ‖x⁻¹‖ ‖y⁻¹‖) ‖y^n/x^m-1‖ with h | h <;> rw [h]
    · rcases max_choice ‖x⁻¹‖ ‖y⁻¹‖ with h | h <;> rw [h]
      · exact hv _ ((le_max_left ..).trans (le_max_left ..))
      exact hv _ ((le_max_right ..).trans (le_max_left ..))
    exact hv _ ((le_max_right ..).trans (le_max_right ..))
  change 1 ≤ cost C H*S
  by_cases hcenter : ‖z-b‖ < R
  swap
  · rw [←inv_mul_cancel₀ hR.ne']
    exact mul_le_mul (hsmall.trans hWC) ((le_of_not_gt hcenter).trans hS) hR.le (cost_pos _ _).le
  have hone : R ≤ 1 := (min_le_right ..).trans (min_le_left ..)
  have he' := he.trans (mul_le_of_le_one_right hS' (hcenter.le.trans hone))
  by_cases hcusps : d ≤ R
  swap
  · rw [←inv_mul_cancel₀ (pow_ne_zero e hR.ne')]
    exact mul_le_mul (hpow.trans hWC)
      ((pow_le_pow_left₀ hR.le (le_of_not_ge hcusps) _).trans he') (by positivity) (cost_pos _ _).le
  have h₁ := hcusps.trans hone
  have hz₁ : dist z b < r := by rw [dist_eq_norm]; exact hcenter.trans_le (min_le_left ..)
  obtain ⟨p, ⟨hp, hv⟩, hp', hzp, hp₁, hp₂⟩ := hl hz₁
  change ‖Andre.j p - b‖ ≤ V * ‖p-u‖^e at hv
  rw [hzp, norm_sub_rev p u] at hv
  rw [norm_sub_rev p u] at hp₁ hp₂
  obtain ⟨w, v, hxw, hyv, hw, hv', _, _, l, _, hlt⟩ := hcusp (ε:=d) hx hy
    ((le_max_left ..).trans (le_max_left ..)) ((le_max_right ..).trans (le_max_left ..))
    (le_max_right ..) ((hcusps.trans (min_le_right ..)).trans (min_le_right ..))
  rw [←hzp, ←hxw] at hm'
  rw [←hzp, ←hyv] at hn'
  rw [←hxw, ←hyv] at hxy
  obtain ⟨a, b', c, ha, hnz, hg⟩ := hB (u:=p) hp (by simp) hw hv' hM hN hm' hn' hxy h₁ l hlt
  rw [sub_self, norm_zero, max_eq_left hd] at hg
  have hg' : ‖quad a b' c p‖ ≤ W*d := hg.trans (mul_le_mul_of_nonneg_right hbig hd)
  by_cases hroot : quad a b' c u = 0
  · have hi := (quad_zero hu hp' hnz hroot).trans hg'
    have hvd : ‖u-p‖ ≤ W^2*d := by
      rw [pow_two, mul_assoc]
      exact ((le_inv_mul_iff₀ hu).mpr hi).trans (mul_le_mul_of_nonneg_right huW (by positivity))
    apply le_of_mul_le_mul_right _ hz'
    rw [one_mul, mul_assoc]
    calc
      ‖z-b‖ ≤ W*(W^2*d)^e := hv.trans
        (mul_le_mul hVW (pow_le_pow_left₀ (norm_nonneg _) hvd _) (by positivity) hW'.le)
      _ = W^(2*e+1)*d^e := by rw [mul_pow, ←pow_mul, pow_succ']; ring
      _ ≤ cost C H*(S*‖z-b‖) := by rw [hC]; exact mul_le_mul (pow_le_pow_right₀ hW (by omega)) he (by positivity) (by positivity)
  have hquad := quad_step hT hp huT hW'.le h₁ (ha.trans hbig) hg'
  have h₀ : 1 ≤ W^2*max d ‖u-p‖ := by
    refine (hgap _ _ _ hroot).trans ((mul_le_mul_of_nonneg_left hquad hL.le).trans ?_)
    rw [pow_two, ←mul_assoc, ←mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLW hW'.le) (by positivity)
  have hlast := power_bound hd (norm_nonneg _) hS' hS' zero_le_one (sq_nonneg W) h₁ hp₁
    (show d^e ≤ 1*S by simpa using he') (hp₂.trans (mul_le_mul_of_nonneg_left hS hU.le)) h₀
  rw [max_self, ←pow_mul] at hlast
  rw [hC, pow_succ]
  exact hlast.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (max_le hW hUW) (by positivity)) hS')

end
end ZilberPink.Legendre.CM.TwoPoles

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Factors DisjointCusp TriangleCusp AffineLine ModelObj IncidenceCount Filter
open CM.PoleLimits CM.Node.HeckeTarget
open scoped Topology
noncomputable section

variable {k : ℕ} {Y : Subvariety (power k).X} {i j u : Fin k}

/-- At a CM limit the three errors, raised to the ramification order,
are required to tend to zero faster than the third invariant approaches b. -/
def ContactPole (Y : Subvariety (power k).X) (i j u : Fin k) : Prop :=
  ∃ (l : Filter (power k).X) (b : ℂ) (m n e : ℕ), l.NeBot ∧
    (∀ᶠ p in l, p ∈ (Y : Set (power k).X)) ∧ 0 < m ∧ 0 < n ∧ 0 < e ∧
    Tendsto (fun p => ‖invariant p i‖) l atTop ∧ Tendsto (fun p => ‖invariant p j‖) l atTop ∧
    Tendsto (fun p => invariant p u) l (𝓝 b) ∧
    Tendsto (fun p => (invariant p i)⁻¹ ^ e / (invariant p u - b)) l (𝓝 0) ∧
    Tendsto (fun p => (invariant p j)⁻¹ ^ e / (invariant p u - b)) l (𝓝 0) ∧
    Tendsto (fun p => (invariant p j ^ n / invariant p i ^ m - 1)^e / (invariant p u - b)) l (𝓝 0) ∧
    ∀ σ : ℂ ≃+* ℂ, CM.TwoPoles.Ramified (σ b) e

/-- One shared pole with CM contact suffices for all optima in the triple. No arithmetic
assumption is imposed on the input curve. -/
theorem ContactPole.finite_triple {Y : Subvariety (power 3).X} {i j u : Fin 3}
    (h : ContactPole Y i j u) (hd : sdim Y ≤ 1) (hij : i ≠ j) :
    (optima (TriangleCusp.joint 3).V.data.e (inside (Y : Set (power 3).X))).Finite := by
  obtain ⟨l, b, m, n, e, hl, hy, _, _, _, hi, hj, hu, _, _, _, hcm⟩ := h
  letI := hl
  exact finite_triple_of_two_poles_cm hd hij hy hi hj hu (hcm (RingEquiv.refl ℂ)).singular

end
end ZilberPink.Legendre.ModularValuation

namespace ZilberPink.Legendre.CM.TwoPoles
open UpperHalfPlane ModularForm EisensteinSeries Filter Coordinates.UpperCharts
open scoped Topology MatrixGroups
noncomputable section

theorem ramified_zero : Ramified 0 3 := by
  let u : ℂ := ρ
  have hu : 0 < u.im := ρ.im_pos
  have he : u^2 = -u - 1 := ρ_sq
  have hq : QuadraticSlope u := ⟨-1, -1, by simpa [sub_eq_add_neg] using he⟩
  let g : SL(2, ℤ) := ⟨!![0, -1;1, 1], by simp [Matrix.det_fin_two]⟩
  have hf : frac g u = u := by
    have hn : u+1 ≠ 0 := by intro h;simpa [hu.ne'] using congrArg Complex.im h
    simp [frac, row, g, div_eq_iff hn]
    linear_combination -he
  let F := Node.lift E₄
  have hF : F u = 0 := by
    have ha := Node.lift_action E₄ g hu
    rw [hf] at ha
    have h₁ : (u+1)^2 = u := by linear_combination he
    have h₂ : (u+1)^4 = -u - 1 := by rw [← show 2*2=4 from rfl, pow_mul, h₁, he]
    have h₃ : F u = (-u - 1) * F u := by
      rw [←h₂]
      simpa [F, g, row] using ha
    by_contra hn
    have h : 1 = -u - 1 := mul_right_cancel₀ hn (by simpa using h₃)
    simpa [hu.ne'] using congrArg Complex.im h
  have hj (p : ℂ) (hp : 0 < p.im) : Andre.j p = F p ^ 3 / Node.disc p := by
    simpa only [F, Node.lift, ofComplex_apply_of_im_pos hp, Andre.j] using
      (Schneider.eisen_quotients p hp).1.symm
  refine ⟨u, hu, hq, by simp [hj u hu, hF], ?_⟩
  obtain ⟨C, hC⟩ := (Node.lift_analytic E₄ hu).differentiableAt.isBigO_sub.bound
  let B := ‖(Node.disc u)⁻¹‖ + 1
  have hd : ContinuousAt (fun p => (Node.disc p)⁻¹) u :=
    (Node.lift_analytic CuspForm.discriminant hu).continuousAt.inv₀ (Node.disc_ne hu)
  refine ⟨B*C^3, ?_⟩
  filter_upwards [hC, hd.norm.tendsto.eventually (gt_mem_nhds (lt_add_one _)),
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hu] with p h₁ h₂ hp
  change ‖F p - F u‖ ≤ _ at h₁
  rw [hF, sub_zero] at h₁
  rw [hj p hp, sub_zero, div_eq_inv_mul, norm_mul, norm_pow, mul_assoc, ←mul_pow]
  exact mul_le_mul h₂.le (pow_le_pow_left₀ (norm_nonneg _) h₁ _) (by positivity) (by unfold B;positivity)

end
end ZilberPink.Legendre.CM.TwoPoles
