import ZilberPink.SchneiderScaled
import ZilberPink.BoundaryMatch.CuspGap
import ZilberPink.BoundaryMatch.SharedPole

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

namespace ZilberPink.Legendre.CM.TwoPoles

open Set PoleLimits IncidenceCount Ordinary
open private fiber_bound cost_le from ZilberPink.BoundaryMatch.SharedPole
noncomputable section

private theorem contact_orbit {b : ℂ} {e : ℕ} (ho : ∀ σ : ℂ ≃+* ℂ, Ramified (σ b) e) (he : 0 < e)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {X Y Z R : Fiber}
    (hX : ∀ i, X.a i = 0) (hY : ∀ i, Y.a i = 0) (hZ : ∀ i, Z.a i = b) (hR : ∀ i, R.a i = 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {t x y z : ℂ} {M N : ℕ}, x ≠ 0 → y ≠ 0 → z ≠ b → 0 < M → 0 < N →
      Correspondence M z x → Correspondence N z y → ¬Correspondence (m*n) x y →
      X.On t (x⁻¹^e/(z-b)) → Y.On t (y⁻¹^e/(z-b)) → Z.On t z → R.On t ((y^n/x^m-1)^e/(z-b)) →
      ∀ σ : ℂ ≃+* ℂ, ‖σ t‖ ≤ cost C (max M N) := by
  have hb : IsAlgebraic ℚ b := singular_alg (ho (RingEquiv.refl ℂ)).singular
  let S := range (fun σ : ℂ ≃+* ℂ => σ b)
  have : Finite S := (finite_conjugates hb).to_subtype
  have hs (p : S) : Ramified p.val e := by
    obtain ⟨σ, hσ⟩ := p.property
    rw [←hσ]
    exact ho σ
  choose A hA hgap using fun p : S => contact_gap he (hs p) hm hn
  obtain ⟨B, hB⟩ := Finite.exists_le A
  have hB' : 1 ≤ B := (hA ⟨b, RingEquiv.refl ℂ, rfl⟩).trans (hB _)
  obtain ⟨Cx, hx, fx⟩ := fiber_bound isAlgebraic_zero X hX hB'
  obtain ⟨Cy, _, fy⟩ := fiber_bound isAlgebraic_zero Y hY hB'
  obtain ⟨Cz, _, fz⟩ := fiber_bound hb Z hZ hB'
  obtain ⟨Cr, _, fr⟩ := fiber_bound isAlgebraic_zero R hR hB'
  refine ⟨max (max Cx Cy) (max Cz Cr), hx.trans ((le_max_left ..).trans (le_max_left ..)), ?_⟩
  intro t x y z M N h₁ h₂ h₃ hM hN ex ey exc xt yt zt rt σ
  let p : S := ⟨σ b, σ, rfl⟩
  have hg := hgap p ((map_ne_zero σ).mpr h₁) ((map_ne_zero σ).mpr h₂) (σ.injective.ne h₃) hM hN
    (ex.map hM σ) (ey.map hN σ) (fun h => exc (by simpa using h.map (mul_pos hm hn) σ.symm))
  have hg' := hg.trans (mul_le_mul_of_nonneg_right (cost_le (hB p) _) (by positivity))
  have hl : 0 < max M N := hM.trans_le (le_max_left ..)
  have hc : 0 ≤ cost B (max M N) := (Real.exp_pos _).le
  simp only [mul_max_of_nonneg _ _ hc, le_max_iff] at hg'
  rcases hg' with (h | h) | (h | h)
  · exact (fx σ hl xt (by simpa [p] using h)).trans (cost_le ((le_max_left ..).trans (le_max_left ..)) _)
  · exact (fy σ hl yt (by simpa [p] using h)).trans (cost_le ((le_max_right ..).trans (le_max_left ..)) _)
  · exact (fz σ hl zt (by simpa [p] using h)).trans (cost_le ((le_max_left ..).trans (le_max_right ..)) _)
  exact (fr σ hl rt (by simpa [p] using h)).trans (cost_le ((le_max_right ..).trans (le_max_right ..)) _)

end
end ZilberPink.Legendre.CM.TwoPoles

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Factors DisjointCusp TriangleCusp AffineLine ModelObj IncidenceCount Filter
open CM.PoleLimits CM.Node.HeckeTarget
open scoped Topology
open private OpenCurve eventually_open extend_parameter from ZilberPink.BoundaryMatch.Finiteness
open private open_at_both finite_of_two_indices from ZilberPink.BoundaryMatch.SharedPole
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

private theorem open_at_contact (hd : sdim Y ≤ 1) (hm : ¬ConstantSlot Y u) {b : ℂ}
    (hb : IsAlgebraic ℚ b) (ha : Chow.DefinedOverAlgebraics (power k).M.chow (Y : Set (power k).X))
    {l : Filter (power k).X} [l.NeBot] (hY : ∀ᶠ p in l, p ∈ (Y : Set (power k).X))
    (hi : Tendsto (fun p => ‖invariant p i‖) l atTop)
    (hj : Tendsto (fun p => ‖invariant p j‖) l atTop) :
    ∃ T : OpenCurve Y, (comap T.val l).NeBot ∧
      (∀ p, invariant (T.val p) i ≠ 0) ∧ (∀ p, invariant (T.val p) j ≠ 0) ∧
      ∀ p, invariant (T.val p) u ≠ b := by
  obtain ⟨L, _, hi', hj'⟩ := open_at_both hd ha hY hi hj
  let U := L.U ∩ {x | invariant x u ≠ b}
  have ho : IsOpen U := L.isOpen.inter (closed_js (origin.slot_regular line k) b).isOpen_compl
  obtain ⟨C, hC⟩ := ((finite_invariant_fiber hd hm b).image (fun x => ‖invariant x i‖)).bddAbove
  have hU : ∀ᶠ x in l, x ∈ U ∩ (Y : Set (power k).X) := by
    filter_upwards [eventually_open L hd hY hi, hi.eventually (eventually_gt_atTop C)] with x hx hp
    exact ⟨⟨hx.1, fun e => hp.not_ge (hC ⟨x, ⟨hx.2, e⟩, rfl⟩)⟩, hx.2⟩
  let T : OpenCurve Y := ⟨U, ho, hU.exists, by
    rintro σ x ⟨⟨hx, hn⟩, hy⟩
    obtain ⟨hx', hy'⟩ := L.invariant σ ⟨hx, hy⟩
    refine ⟨⟨hx', ?_⟩, hy'⟩
    change invariant ((DisjointCusp.stable k).act σ x) u ≠ b
    rw [invariant_act, ←σ.fix hb]
    exact σ.injective.ne hn, fun _ h => L.good ⟨h.1.1, h.2⟩⟩
  refine ⟨T, comap_neBot_iff_frequently.mpr ?_, fun p => ?_, fun p => ?_, fun p => p.property.1.2⟩
  · exact hU.frequently.mono fun x hx => ⟨⟨x, hx⟩, rfl⟩
  · exact hi' ⟨p.val, p.property.1.1, p.property.2⟩
  exact hj' ⟨p.val, p.property.1.1, p.property.2⟩

open private exists_detector from ZilberPink.PoleCurve.Parameter

private theorem contact_parameter {B : ModelObj} {hb : B.M.StableOverAlgebraics}
    (hd : sdim (whole B.X) ≤ 1) {s f g z v : B.X → ℂ}
    (hs : Scalar hb s) (hf : Scalar hb f) (hg : Scalar hb g) (hz : Scalar hb z) (hv : Scalar hb v)
    (hne : ∀ x, s x ≠ 0) {b : Coeff} (l : Filter B.X) [l.NeBot] (hs' : Tendsto s l (𝓝 0))
    (hf' : Tendsto f l (𝓝 0)) (hg' : Tendsto g l (𝓝 0)) (hz' : Tendsto z l (𝓝 (b:ℂ)))
    (hv' : Tendsto v l (𝓝 0)) :
    ∃ (t : B.X → ℂ) (X F G Z R : Fiber), (∀ w, {x | t x = w}.Finite) ∧ (∀ i, X.a i = 0) ∧
      (∀ i, F.a i = 0) ∧ (∀ i, G.a i = 0) ∧ (∀ i, Z.a i = (b:ℂ)) ∧ (∀ i, R.a i = 0) ∧
      ∀ x, X.On (t x) (s x) ∧ F.On (t x) (f x) ∧ G.On (t x) (g x) ∧ Z.On (t x) (z x) ∧ R.On (t x) (v x) := by
  obtain ⟨p, hp, ep⟩ := compress hd hs hf hg hne 0 0
  obtain ⟨q, hq, eq⟩ := compress hd hs hz hv hne b 0
  obtain ⟨r, hr, er⟩ := compress hd hs hp hq hne 0 0
  have hr' := (er l hs').mpr ⟨(ep l hs').mpr ⟨hf', hg'⟩, (eq l hs').mpr ⟨hz', hv'⟩⟩
  obtain ⟨t, ht, h⟩ := exists_detector hd hs hr hne hs' hr'
  obtain ⟨X, hX, hx⟩ := h s hs 0 (fun _ _ a _ => a)
  obtain ⟨F, hF, h₁⟩ := h f hf 0 (fun m _ a c => ((ep m a).mp ((er m a).mp c).1).1)
  obtain ⟨G, hG, h₂⟩ := h g hg 0 (fun m _ a c => ((ep m a).mp ((er m a).mp c).1).2)
  obtain ⟨Z, hZ, h₃⟩ := h z hz b (fun m _ a c => ((eq m a).mp ((er m a).mp c).2).1)
  obtain ⟨R, hR, h₄⟩ := h v hv 0 (fun m _ a c => ((eq m a).mp ((er m a).mp c).2).2)
  exact ⟨t, X, F, G, Z, R, ht, hX, hF, hG, hZ, hR, fun x => ⟨hx x, h₁ x, h₂ x, h₃ x, h₄ x⟩⟩

private theorem ContactPole.parameter (h : ContactPole Y i j u) (hd : sdim Y ≤ 1)
    (hmv : ¬ConstantSlot Y u) (ha : Chow.DefinedOverAlgebraics (power k).M.chow (Y : Set (power k).X)) :
    ∃ (b : ℂ) (m n e : ℕ) (t : (power k).X → ℂ) (X F G Z R : Fiber),
      (∀ σ : ℂ ≃+* ℂ, CM.TwoPoles.Ramified (σ b) e) ∧ 0 < m ∧ 0 < n ∧ 0 < e ∧
      (∀ w, {p ∈ (Y : Set (power k).X) | t p = w}.Finite) ∧
      (∀ a, X.a a = 0) ∧ (∀ a, F.a a = 0) ∧ (∀ a, G.a a = 0) ∧ (∀ a, Z.a a = b) ∧ (∀ a, R.a a = 0) ∧
      ∀ p ∈ (Y : Set (power k).X), X.On (t p) (invariant p i)⁻¹ ∧
        F.On (t p) ((invariant p i)⁻¹ ^ e / (invariant p u - b)) ∧
        G.On (t p) ((invariant p j)⁻¹ ^ e / (invariant p u - b)) ∧
        Z.On (t p) (invariant p u) ∧
        R.On (t p) ((invariant p j ^ n / invariant p i ^ m - 1)^e / (invariant p u - b)) := by
  obtain ⟨l, b, m, n, e, hl, hy, hm, hn, he, hi, hj, hu, hf', hg', hr, hram⟩ := h
  letI := hl
  have hb : IsAlgebraic ℚ b := singular_alg (hram (RingEquiv.refl ℂ)).singular
  obtain ⟨T, hl', hi', hj', hu'⟩ := open_at_contact hd hmv hb ha hy hi hj
  let l' := comap T.val l
  have : l'.NeBot := hl'
  have ht : Tendsto T.val l' l := tendsto_comap
  let b' : Coeff := ⟨b, mem_algebraicClosure_iff.mpr hb⟩
  let f (r : Fin k) (x : T.obj.X) := invariant (T.val x) r
  have hf (r : Fin k) : Scalar T.stable (f r) := by
    have h : Scalar (DisjointCusp.stable k) (fun x => invariant x r) :=
      ⟨regular_jMap.comp (origin.slot_regular line k r), fun σ x => invariant_act σ x r⟩
    exact h.restrict T
  have hs := (hf i).inv hi'
  have hsub : Scalar T.stable (fun p => f u p - b) := by
    simpa [b'] using (hf u).shear (hf u) 0 b'
  have ha' {g : T.obj.X → ℂ} (hg : Scalar T.stable g) :
      Scalar T.stable (fun p => g p ^ e / (f u p - b)) := by
    let P : MvPolynomial (Fin 2) Coeff := MvPolynomial.X 0 ^ e * MvPolynomial.X 1
    simpa [P, div_eq_mul_inv] using hg.pair (hsub.inv (fun p => sub_ne_zero.mpr (hu' p))) P
  have hratio : Scalar T.stable (fun p => f j p ^ n / f i p ^ m - 1) := by
    let P : MvPolynomial (Fin 2) Coeff := MvPolynomial.X 0 ^ n * MvPolynomial.X 1 ^ m - 1
    simpa [P, div_eq_mul_inv] using (hf j).pair hs P
  have hinv : Tendsto (fun p => (f i p)⁻¹) l' (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [f, norm_inv, Function.comp_def] using tendsto_inv_atTop_zero.comp (hi.comp ht)
  obtain ⟨s, X, F, G, Z, R, hs', hX, hF, hG, hZ, hR, heq⟩ :=
    contact_parameter (T.dimension.le.trans hd) hs (ha' hs) (ha' ((hf j).inv hj')) (hf u)
      (ha' hratio) (fun p => inv_ne_zero (hi' p)) (b := b') l'
      hinv (hf'.comp ht) (hg'.comp ht) (hu.comp ht) (hr.comp ht)
  obtain ⟨t, ht', he'⟩ := extend_parameter T hd s hs'
  refine ⟨b, m, n, e, t, X, F, G, Z, R, hram, hm, hn, he, ht', hX, hF, hG, hZ, hR, fun p hp => ?_⟩
  rcases he' p hp with e | ⟨q, rfl, e⟩
  · simp only [e, Fiber.On, ne_eq, not_true_eq_false, false_implies, and_self]
  rw [e]
  exact heq q

open ConjugateCount AffineLine
open private algebraic_of_scaled from ZilberPink.BoundaryMatch.Matches

/-- One shared pole with CM contact suffices for all optima in the triple. No arithmetic
assumption is imposed on the input curve. -/
theorem ContactPole.finite_triple {Y : Subvariety (power 3).X} {i j u : Fin 3}
    (h : ContactPole Y i j u) (hd : sdim Y ≤ 1) (hij : i ≠ j) :
    (optima (TriangleCusp.joint 3).V.data.e (inside (Y : Set (power 3).X))).Finite := by
  by_cases ha : Chow.DefinedOverAlgebraics (power 3).M.chow (Y : Set (power 3).X)
  swap
  · exact cube_finite_nonarithmetic Y ha
  apply finite_triple_of_ordinary hd
  intro _ hr hmove
  obtain ⟨b, m, n, e, t, X, F, G, Z, R, ho, hm, hn, he', hf, hX, hF, hG, hZ, hR, he⟩ :=
    h.parameter hd (hmove u) ha
  have hs : b ∈ Andre.singular := (ho (RingEquiv.refl ℂ)).singular
  have hb := singular_integral hs
  obtain ⟨P, hP, hp⟩ := X.auxiliary_relation hX
  obtain ⟨D, hD, hden⟩ := X.denominator_aux Z hX (fun a => (hZ a).symm ▸ hb)
  obtain ⟨C, hC, hbound⟩ := CM.TwoPoles.contact_orbit ho he' hm hn hF hG hZ hR
  let E := {p ∈ (Y : Set (power 3).X) | t p = 0 ∨ invariant p i = 0 ∨ invariant p j = 0 ∨
    CM.Correspondence (m * n) (invariant p i) (invariant p j)}
  have hE : E.Finite := by
    apply ((hf 0).union ((finite_invariant_fiber hd (hmove i) 0).union
      ((finite_invariant_fiber hd (hmove j) 0).union (bounded_matches hd hij hr (m*n))))).subset
    rintro p ⟨hy, ht | hi | hj | he⟩
    · exact .inl ⟨hy, ht⟩
    · exact .inr (.inl ⟨hy, hi⟩)
    · exact .inr (.inr (.inl ⟨hy, hj⟩))
    exact .inr (.inr (.inr ⟨hy, m*n, mul_pos hm hn, le_rfl, he⟩))
  let S := ordinaryTriples Y \ E
  have hS : S ⊆ DisjointCusp.below (TriangleCusp.joint 3).V Y :=
    fun _ hx => ordinaryTriples_subset hd hr hx.1
  have hnz (p) (h : p ∈ S) : t p ≠ 0 ∧ invariant p i ≠ 0 ∧ invariant p j ≠ 0 ∧
      ¬ CM.Correspondence (m*n) (invariant p i) (invariant p j) := by
    simpa only [E, mem_setOf_eq, h.1.1, true_and, not_or] using h.2
  have hc (p) (h : p ∈ S) : IsIntegral ℤ ((D : ℂ) * t p) :=
    hden (hnz p h).2.1 (he p h.1.1).1 (he p h.1.1).2.2.2.1 (h.1.2.2 i u)
  have hD' : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hD)
  have hfin : S.Finite := by
    apply finite_of_two_indices hd (hmove i) hS t
      (fun w => (hf w).subset (fun _ h => ⟨h.1.1.1, h.2⟩)) hP
      (fun p h => hp (hnz p h).2.1 (hnz p h).1 (he p h.1.1).1)
      (fun _ h => h.1.2.2 u i) (fun _ h => h.1.2.2 u j)
      (fun p h => ⟨algebraic_invariant_below hd ha (hS h) i, algebraic_invariant_below hd ha (hS h) u,
        algebraic_of_scaled hD (hc p h)⟩) (show 0 ≤ Real.log (D : ℝ) + C by linarith) 72
    intro p h M N hM hN e₁ e₂ K _ w hw
    obtain ⟨_, hi, hj, hex⟩ := hnz p h
    obtain ⟨_, h₁, h₂, h₃, h₄⟩ := he p h.1.1
    have hz : invariant p u ≠ b := fun eq => h.1.2.1 u (eq.symm ▸ hs)
    have hb := hbound hi hj hz hM hN e₁ e₂ hex h₁ h₂ h₃ h₄
    have hd := hc p h
    rw [←hw] at hd hb
    have hL : 1 ≤ (1 + Real.log ((max M N : ℕ) : ℝ))^72 := one_le_pow₀
      (le_add_of_nonneg_right (Real.log_nonneg (Nat.one_le_cast.mpr (hM.trans_le (le_max_left ..)))))
    exact (height_of_orbit K w hD hd (mul_nonneg (zero_le_one.trans hC) (zero_le_one.trans hL)) hb).trans
      (by rw [add_mul]; exact add_le_add_left (le_mul_of_one_le_right hD' hL) _)
  exact (hE.union hfin).subset (fun p hp => (em (p ∈ E)).imp_right (fun h => ⟨hp, h⟩))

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
