import ZilberPink.FrameConjugateInverse
import ZilberPink.Recenter.Conic
import ZilberPink.SeparatedSpectrumPower

/-!
# Matching two period germs through a critical point
-/

/-!
## Conjugating a change of parameter at a critical point

Only Taylor coefficients are conjugated. The two changes of
parameter are obtained from separate analytic inverse functions.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open FrameConjugate FrameTaylor Filter
open scoped Topology
noncomputable section

variable {σ : ℂ ≃+* ℂ} {n : ℕ} {f g u v : ℂ → ℂ}

theorem related_iff : Related σ n f g ↔ AnalyticAt ℂ f 0 ∧ AnalyticAt ℂ g 0 ∧
    ∀ i < n, iteratedDeriv i g 0 = σ (iteratedDeriv i f 0) := by
  constructor
  · intro h
    refine ⟨h.first, h.second, fun i hi => ?_⟩
    have he := h.coeff hi
    simp only [OrbitDescent.Jet.coeff, map_div₀, map_natCast] at he
    exact (div_left_inj' (Nat.cast_ne_zero.mpr i.factorial_ne_zero)).mp he
  rintro ⟨hf, hg, he⟩
  refine ⟨hf, hg, fun i hi => ?_⟩
  simp only [scaled, one_pow, one_mul, OrbitDescent.Jet.coeff, map_div₀, map_natCast, he i hi]

private theorem next (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    Related σ (n+1) f g ↔ g 0 = σ (f 0) ∧ Related σ n (deriv f) (deriv g) := by
  constructor
  · intro h
    refine ⟨by simpa using h.eq 0 (by omega), related_iff.mpr ⟨hf.deriv, hg.deriv, fun i hi => ?_⟩⟩
    simpa only [iteratedDeriv_succ'] using (related_iff.mp h).2.2 (i+1) (by omega)
  rintro ⟨hz, h⟩
  refine related_iff.mpr ⟨hf, hg, ?_⟩
  rintro (_|i) hi
  · simpa using hz
  rw [iteratedDeriv_succ', iteratedDeriv_succ']
  exact (related_iff.mp h).2.2 i (by omega)

private theorem truncate (h : Related σ (n+1) f g) : Related σ n f g :=
  ⟨h.first, h.second, fun i hi => h.eq i (by omega)⟩

private theorem diff_comp (hf : AnalyticAt ℂ f 0) (hu : AnalyticAt ℂ u 0) (h : u 0 = 0) :
    (fun t => deriv f (u t) * deriv u t) =ᶠ[𝓝 0] deriv (f ∘ u) := by
  have ht := h ▸ hu.continuousAt.tendsto
  filter_upwards [hu.eventually_analyticAt, ht.eventually hf.eventually_analyticAt] with t hs hr
  exact (hr.differentiableAt.hasDerivAt.comp t hs.differentiableAt.hasDerivAt).deriv.symm

theorem related_comp (hf : Related σ n f g) (hu : Related σ n u v) (h : u 0 = 0) (h' : v 0 = 0) :
    Related σ n (f ∘ u) (g ∘ v) := by
  induction n generalizing f g with
  | zero => exact ⟨hf.first.comp_of_eq hu.first h, hf.second.comp_of_eq hu.second h', fun _ hi => by omega⟩
  | succ n ih =>
    obtain ⟨hz, hd⟩ := (next hf.first hf.second).mp hf
    have he := ((next hu.first hu.second).mp hu).2
    apply (next (hf.first.comp_of_eq hu.first h) (hf.second.comp_of_eq hu.second h')).mpr
    exact ⟨by simpa [h, h'] using hz, ((ih hd (truncate hu)).mul he).congr
      (diff_comp hf.first hu.first h) (diff_comp hf.second hu.second h')⟩

private theorem related_inv (h : Related σ n f g) (hf : f 0 ≠ 0) (hg : g 0 ≠ 0) :
    Related σ n (fun t => (f t)⁻¹) (fun t => (g t)⁻¹) := by
  induction n with
  | zero => exact ⟨h.first.inv hf, h.second.inv hg, fun _ hi => by omega⟩
  | succ n ih =>
    have he := ((next h.first h.second).mp h).1
    have hr : Related σ (n+1) (fun _ => (f 0)⁻¹) (fun _ => (g 0)⁻¹) := by
      simpa [he] using (Related.const (σ := σ) (n := n+1) (f 0)⁻¹)
    have hs := (Related.const (σ := σ) 1).sub (hr.mul h)
    refine (hr.add (hs.mul_next (ih (truncate h)) (by simp [hf]))).congr ?_ ?_
    · filter_upwards [h.first.continuousAt.eventually_ne hf] with t ht
      rw [sub_mul, one_mul, mul_assoc, mul_inv_cancel₀ ht, mul_one]
      abel
    filter_upwards [h.second.continuousAt.eventually_ne hg] with t ht
    rw [map_one, sub_mul, one_mul, mul_assoc, mul_inv_cancel₀ ht, mul_one]
    abel

private theorem initial_power (hf : AnalyticAt ℂ f 0) (m k : ℕ) :
    scaled 1 (fun t => t^m * f t) k = if m ≤ k then scaled 1 f (k-m) else 0 := by
  have ht (j : ℕ) : scaled 1 (fun t : ℂ => t^m) j = if j = m then 1 else 0 := by
    unfold scaled OrbitDescent.Jet.coeff
    rw [iteratedDeriv_fun_pow_zero]
    by_cases h : j = m <;> simp [h, Nat.factorial_ne_zero]
  rw [scaled_mul _ (show AnalyticAt ℂ (fun t : ℂ => t^m) 0 from analyticAt_id.pow m) hf]
  simp [ht, ite_mul]

private theorem factor (h : ∀ n, Related σ n f g)
    (hn : ¬ ∀ᶠ t in 𝓝 0, f t = 0) (hm : ¬ ∀ᶠ t in 𝓝 0, g t = 0) (h₀ : f 0 = 0) :
    ∃ (m : ℕ) (u v : ℂ → ℂ), 0 < m ∧ u 0 ≠ 0 ∧ (∀ n, Related σ n u v) ∧
      (∀ᶠ t in 𝓝 0, f t = t^m * u t) ∧ (∀ᶠ t in 𝓝 0, g t = t^m * v t) := by
  obtain ⟨m, u, hu, hz, he⟩ := (h 0).first.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hn
  obtain ⟨l, v, hv, hw, ht⟩ := (h 0).second.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hm
  simp only [sub_zero, smul_eq_mul] at he ht
  have hi (k) : (if l ≤ k then scaled 1 v (k-l) else 0) = σ (if m ≤ k then scaled 1 u (k-m) else 0) := by
    rw [←initial_power hv, ←initial_power hu, ←scaled_congr _ ht, ←scaled_congr _ he]
    exact (h (k+1)).eq k (by omega)
  have hml : m = l := by
    rcases lt_trichotomy m l with hl|hl|hl
    · simpa [hl.not_ge, hz] using (hi m).symm
    · exact hl
    simpa [hl.not_ge, hw] using hi l
  subst l
  refine ⟨m, u, v, Nat.pos_of_ne_zero (fun hz' => ?_), hz, fun n => ⟨hu, hv, fun j _ => ?_⟩, he, ht⟩
  · simpa [h₀, hz', hz] using he.self_of_nhds.symm
  simpa using hi (m+j)

theorem related_zero (h : ∀ n, Related σ n f g) :
    (∀ᶠ t in 𝓝 0, f t = 0) ↔ (∀ᶠ t in 𝓝 0, g t = 0) := by
  have hd (k) := (related_iff.mp (h (k+1))).2.2 k (Nat.lt_succ_self k)
  constructor
  · intro hh
    apply Fuchsian.FilteredLine.DifferentialTests.germ_zero (h 0).second
    intro k
    have he : f =ᶠ[𝓝 0] fun _ => 0 := hh
    rw [hd, he.iteratedDeriv_eq]
    simp
  intro hh
  apply Fuchsian.FilteredLine.DifferentialTests.germ_zero (h 0).first
  intro k
  have he : g =ᶠ[𝓝 0] fun _ => 0 := hh
  apply σ.injective
  rw [←hd, he.iteratedDeriv_eq]
  simp

private theorem diff_root {m : ℕ} (hm : 0 < m) (hu : AnalyticAt ℂ u 0) (hn : u 0 ≠ 0)
    (he : (fun t => (u t)^m) =ᶠ[𝓝 0] f) :
    (fun t => deriv f t * ((m : ℂ) * (u t)^(m-1))⁻¹) =ᶠ[𝓝 0] deriv u := by
  filter_upwards [hu.eventually_analyticAt, hu.continuousAt.eventually_ne hn, he.eventually_nhds] with t ht hz he
  change (fun z => (u z)^m) =ᶠ[𝓝 t] f at he
  have hh : deriv f t = (m : ℂ) * (u t)^(m-1) * deriv u t :=
    (he.deriv_eq.symm).trans (ht.differentiableAt.hasDerivAt.pow m).deriv
  rw [hh, mul_comm _ (deriv u t), mul_assoc, mul_inv_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne')
    (pow_ne_zero _ hz)), mul_one]

private theorem unit_root (h : ∀ n, Related σ n f g) (hz : f 0 ≠ 0) {m : ℕ} (hm : 0 < m) :
    ∃ u v : ℂ → ℂ, u 0 ≠ 0 ∧ (∀ n, Related σ n u v) ∧
      (∀ᶠ t in 𝓝 0, (u t)^m = f t) ∧ (∀ᶠ t in 𝓝 0, (v t)^m = g t) := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (f 0) hm
  have hn : a ≠ 0 := fun he => hz (by rw [←ha, he, zero_pow hm.ne'])
  have hb : (σ a)^m = g 0 := by rw [← map_pow, ha, ((next (h 1).first (h 1).second).mp (h 1)).1]
  obtain ⟨q, hq, hq₀, _, he⟩ := ComplexGerms.Arc.power_inverse hm hn
  obtain ⟨p, hp, hp₀, _, ht⟩ := ComplexGerms.Arc.power_inverse hm ((map_ne_zero σ).mpr hn)
  rw [ha] at hq hq₀ he
  rw [hb] at hp hp₀ ht
  let u := q ∘ f
  let v := p ∘ g
  have hu : AnalyticAt ℂ u 0 := hq.comp (h 0).first
  have hv : AnalyticAt ℂ v 0 := hp.comp (h 0).second
  have hu₀ : u 0 ≠ 0 := hq₀.trans_ne hn
  have hv₀ : v 0 ≠ 0 := hp₀.trans_ne ((map_ne_zero σ).mpr hn)
  have he' : (fun t => (u t)^m) =ᶠ[𝓝 0] f := (h 0).first.continuousAt.eventually he
  have ht' : (fun t => (v t)^m) =ᶠ[𝓝 0] g := (h 0).second.continuousAt.eventually ht
  refine ⟨u, v, hu₀, ?_, he', ht'⟩
  intro n
  induction n with
  | zero => exact ⟨hu, hv, fun _ hi => by omega⟩
  | succ n ih =>
    have hc : Related σ n (fun t => (m:ℂ) * (u t)^(m-1)) (fun t => (m:ℂ) * (v t)^(m-1)) := by
      simpa only [map_natCast] using (Related.const (σ := σ) (m:ℂ)).mul (ih.pow (m-1))
    have hi := related_inv hc (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (pow_ne_zero _ hu₀))
      (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (pow_ne_zero _ hv₀))
    have hd := ((next (h 0).first (h 0).second).mp (h (n+1))).2
    apply (next hu hv).mpr
    exact ⟨hp₀.trans (congrArg σ hq₀.symm), (hd.mul hi).congr (diff_root hm hu hu₀ he') (diff_root hm hv hv₀ ht')⟩

private theorem invert_unit (hf : AnalyticAt ℂ f 0) (h₀ : f 0 ≠ 0) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 = 0 ∧ (∀ᶠ t in 𝓝 0, u t * f (u t) = t) ∧
      (fun t => t * (f (u t))⁻¹) =ᶠ[𝓝 0] u := by
  let A := fun t => t * f t
  have hA : AnalyticAt ℂ A 0 := analyticAt_id.mul hf
  have ha : A 0 = 0 := zero_mul _
  have hd : deriv A 0 ≠ 0 := by
    have he := ((hasDerivAt_id' (0:ℂ)).mul hf.differentiableAt.hasDerivAt).deriv
    change deriv A 0 = _ at he
    simpa [he] using h₀
  let u := hA.hasStrictDerivAt.localInverse A (deriv A 0) 0 hd
  have hu : AnalyticAt ℂ u (A 0) := hA.analyticAt_localInverse hd
  have hu₀ : u (A 0) = 0 := (hA.hasStrictDerivAt.eventually_left_inverse hd).self_of_nhds
  have ht : ∀ᶠ t in 𝓝 (A 0), u t * f (u t) = t := hA.hasStrictDerivAt.eventually_right_inverse hd
  rw [ha] at hu hu₀ ht
  have hi : Tendsto u (𝓝 0) (𝓝 0) := by simpa [hu₀] using hu.continuousAt.tendsto
  refine ⟨u, hu, hu₀, ht, ?_⟩
  filter_upwards [ht, hi.eventually (hf.continuousAt.eventually_ne h₀)] with t he hn
  exact (eq_mul_inv_iff_mul_eq₀ hn).mpr he |>.symm

private theorem normalize_parameter (h : ∀ n, Related σ n f g) (hf : ¬ ∀ᶠ t in 𝓝 0, f t = 0)
    (h₀ : f 0 = 0) :
    ∃ (m : ℕ) (u v : ℂ → ℂ), 0 < m ∧ (∀ n, Related σ n u v) ∧ u 0 = 0 ∧ v 0 = 0 ∧
      (∀ᶠ t in 𝓝 0, f (u t) = t^m) ∧ ∀ᶠ t in 𝓝 0, g (v t) = t^m := by
  obtain ⟨m, a, b, hm, ha, hr, he, he'⟩ := factor h hf ((related_zero h).not.mp hf) h₀
  obtain ⟨p, q, hp, hs, ht, ht'⟩ := unit_root hr ha hm
  have hq : q 0 ≠ 0 := ((next (hs 0).first (hs 0).second).mp (hs 1)).1.trans_ne ((map_ne_zero σ).mpr hp)
  obtain ⟨u, hu, h₁, hk, hk'⟩ := invert_unit (hs 0).first hp
  obtain ⟨v, hv, h₂, hl, hl'⟩ := invert_unit (hs 0).second hq
  refine ⟨m, u, v, hm, ?_, h₁, h₂, ?_, ?_⟩
  · intro n
    induction n with
    | zero => exact ⟨hu, hv, fun _ hi => by omega⟩
    | succ n ih =>
      have hc := related_comp (inverse hs hp n) ih h₁ h₂
      exact (Related.id.mul_next hc rfl).congr hk' hl'
  · filter_upwards [(h₁ ▸ hu.continuousAt.tendsto).eventually (he.and ht), hk] with t h he
    rw [h.1, ←h.2, ←mul_pow, he]
  filter_upwards [(h₂ ▸ hv.continuousAt.tendsto).eventually (he'.and ht'), hl] with t h he
  rw [h.1, ←h.2, ←mul_pow, he]

private theorem factor_path {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {a b : ℂ → ℂ}
    (hb : AnalyticAt ℂ b 0) (he : ∀ᶠ t in 𝓝 0, f t = t^m * a t)
    (ht : ∀ᶠ t in 𝓝 0, b t ^ n = a t) (hu : ∀ᶠ t in 𝓝 0, g (u t) = t^n) :
    ∀ᶠ t in 𝓝 0, f (t^n) = g (u (t^m * b (t^n))) := by
  let x := fun t : ℂ => t^n
  let y := fun t : ℂ => t^m * b (t^n)
  have hx : AnalyticAt ℂ x 0 := analyticAt_id.pow n
  have hx₀ : x 0 = 0 := zero_pow hn.ne'
  have hy : AnalyticAt ℂ y 0 := (analyticAt_id.pow m).mul (hb.comp_of_eq hx hx₀)
  have hy₀ : y 0 = 0 := by simp [y, hm.ne']
  filter_upwards [(hx₀ ▸ hx.continuousAt.tendsto).eventually (he.and ht),
    (hy₀ ▸ hy.continuousAt.tendsto).eventually hu] with t h hh
  change f (x t) = g (u (y t))
  rw [h.1, ←h.2, hh]
  simp only [x, y, mul_pow, pow_right_comm]

/-- Simultaneous ramification for two pairs of conjugate germs.
Neither first derivative is required to be nonzero. -/
theorem conjugate_branch {f' g' : ℂ → ℂ}
    (hf : ∀ n, Related σ n f f') (hg : ∀ n, Related σ n g g')
    (hf₀ : f 0 = 0) (hg₀ : g 0 = 0) (hv : ¬ ∀ᶠ t in 𝓝 0, f t = 0) (hw : ¬ ∀ᶠ t in 𝓝 0, g t = 0) :
    ∃ (n : ℕ) (s s' : ℂ → ℂ), 0 < n ∧ (∀ k, Related σ k s s') ∧ s 0 = 0 ∧ s' 0 = 0 ∧
      (∀ᶠ t in 𝓝 0, f (t^n) = g (s t)) ∧ ∀ᶠ t in 𝓝 0, f' (t^n) = g' (s' t) := by
  obtain ⟨n, u, v, hn, hq, hu, hv', h₁, h₂⟩ := normalize_parameter hg hw hg₀
  obtain ⟨m, a, b, hm, ha, hr, he, he'⟩ := factor hf hv ((related_zero hf).not.mp hv) hf₀
  obtain ⟨p, q, _, hs, ht, ht'⟩ := unit_root hr ha hn
  let x := fun t : ℂ => t^m * p (t^n)
  let y := fun t : ℂ => t^m * q (t^n)
  have hx : x 0 = 0 := by simp [x, hm.ne']
  have hy : y 0 = 0 := by simp [y, hm.ne']
  have hxy k : Related σ k x y := (Related.id.pow m).mul
    (related_comp (hs k) (Related.id.pow n) (zero_pow hn.ne') (zero_pow hn.ne'))
  exact ⟨n, u ∘ x, v ∘ y, hn, fun k => related_comp (hq k) (hxy k) hx hy,
    by simp [hx, hu], by simp [hy, hv'], factor_path hm hn (hs 0).first he ht h₁,
    factor_path hm hn (hs 0).second he' ht' h₂⟩

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Transporting a projective correspondence on two conic germs
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open FrameConjugate Fuchsian.SpinSquare Rotation Filter Matrix
open scoped Topology
noncomputable section

/-- Conjugation of the Taylor coefficients in the given coordinates. -/
def VectorJets (σ : ArithmeticAut) (u v : ℂ → Vec 3) : Prop :=
  ∀ i n, Related σ.toRingEquiv n (fun t => u t i) (fun t => v t i)

variable {σ : ArithmeticAut} {u v U V : ℂ → Vec 3}

namespace VectorJets

theorem dot (h : VectorJets σ u U) (x : Vec 3) (n : ℕ) :
    Related σ.toRingEquiv n (fun t => x ⬝ᵥ u t) (fun t => (σ ∘ x) ⬝ᵥ U t) := by
  have hj (i : Fin 3) := (Related.const (x i)).mul (h i n)
  simp only [dotProduct, Fin.sum_univ_three, Function.comp_apply]
  exact ((hj 0).add (hj 1)).add (hj 2)

theorem action (h : VectorJets σ u U) (A : Mat 3) :
    VectorJets σ (fun t => A.mulVec (u t)) (fun t => (A.map σ).mulVec (U t)) :=
  fun i n => h.dot (A i) n

theorem comp (h : VectorJets σ u U) {f g : ℂ → ℂ}
    (hr : ∀ n, Related σ.toRingEquiv n f g) (hz : f 0 = 0) (hz' : g 0 = 0) :
    VectorJets σ (u ∘ f) (U ∘ g) := fun i n => related_comp (h i n) (hr n) hz hz'

theorem spans (h : VectorJets σ u U) (hu : SpanningGerm u) : SpanningGerm U := by
  intro w hw
  let z := σ.toRingEquiv.symm ∘ w
  have he : σ ∘ z = w := funext fun i => σ.toRingEquiv.apply_symm_apply (w i)
  have hz : z = 0 := hu z ((related_zero (h.dot z)).mpr (by rwa [he]))
  rw [←he, hz]
  ext; simp

theorem minors (h : VectorJets σ u U) (hv : VectorJets σ v V)
    (he : ∀ᶠ t in 𝓝 0, ∃ c : ℂ, u t = c • v t) :
    ∀ᶠ t in 𝓝 0, ∀ i j, U t i * V t j = U t j * V t i := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  have hr n := ((h i n).mul (hv j n)).sub ((h j n).mul (hv i n))
  have hh := (related_zero hr).mp (he.mono fun _ ⟨a, ha⟩ => by
    simp only [ha, Pi.smul_apply, smul_eq_mul, mul_right_comm, sub_self])
  exact hh.mono fun _ ht => sub_eq_zero.mp ht

variable {a : Fin 3 → ℤ} {B : Mat 3}

private def slope (σ : ArithmeticAut) (J : Indices a) (B : Mat 3) (u : ℂ → Vec 3) (t : ℂ) :=
  ((B⁻¹.map σ).mulVec (u t)) J.j / ((B⁻¹.map σ).mulVec (u t)) J.i

theorem parameter_jets (h : VectorJets σ u U) (J : Indices a) (hi : component B J.i (u 0) ≠ 0) :
    ∃ f : ℂ → ℂ, ∀ n, Related σ.toRingEquiv n (parameter J B u) f := by
  have he := h.action B⁻¹
  refine ⟨slope σ J B U, fun n => ?_⟩
  have hh := (he J.j n).mul (inverse (he J.i) hi n)
  change Related _ _ (fun t => B⁻¹.mulVec (u t) J.j / B⁻¹.mulVec (u t) J.i)
    (fun t => ((B⁻¹.map σ).mulVec (U t)) J.j / ((B⁻¹.map σ).mulVec (U t)) J.i)
  simpa only [div_eq_mul_inv] using hh

end VectorJets

theorem SpanningGerm.of_action (A : Mat 3) (hA : A.det ≠ 0) (h : SpanningGerm (fun t => A.mulVec (u t))) :
    SpanningGerm u := by
  intro w hw
  have he : w ᵥ* A⁻¹ = 0 := h _ (hw.mono fun t ht => by
    simpa only [← dotProduct_mulVec, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA), one_mulVec] using ht)
  simpa only [vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA), vecMul_one, zero_vecMul]
    using congrArg (fun v => v ᵥ* A) he

private theorem pull_minors {A : Mat 3} (hA : A.det ≠ 0) {x y : Vec 3}
    (h : ∀ i j, x i * A.mulVec y j = x j * A.mulVec y i) :
    ∀ i j, (A⁻¹.mulVec x) i * y j = (A⁻¹.mulVec x) j * y i := by
  have he : A⁻¹.mulVec (A.mulVec y) = y := by
    rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA), one_mulVec]
  by_cases hn : A.mulVec y = 0
  · rw [hn, mulVec_zero] at he
    simp [←he]
  obtain ⟨k, hk⟩ : ∃ k, A.mulVec y k ≠ 0 := by by_contra! hh; exact hn (funext hh)
  let c := x k / A.mulVec y k
  have hx : x = c • A.mulVec y := by
    funext i
    change x i = x k / A.mulVec y k * A.mulVec y i
    rw [div_mul_eq_mul_div, eq_div_iff hk]
    exact h i k
  intro i j
  rw [hx, mulVec_smul, he]
  simp only [Pi.smul_apply, smul_eq_mul, mul_right_comm]

variable {a : Fin 3 → ℤ} {Q : Matrix (Fin 3) (Fin 3) ℚ} {B A : Mat 3}

theorem conjugate_conics (J : Indices a) (hB : Polarized 0 a Q B)
    (hu : MovingConic a Q B u) (hv : MovingConic a Q B v)
    (hU : VectorJets σ u U) (hV : VectorJets σ v (fun t => A.mulVec (V t))) (hA : A.det ≠ 0) :
    ∃ (n : ℕ) (s s' : ℂ → ℂ), 0 < n ∧ (∀ k, Related σ.toRingEquiv k s s') ∧ s 0 = 0 ∧ s' 0 = 0 ∧
      (∀ᶠ t in 𝓝 0, ∃ c : ℂ, u (t^n) = c • v (s t)) ∧
      Carries A⁻¹ (fun t => U (t^n)) (V ∘ s') := by
  obtain ⟨_, h₀, hf⟩ := hu.parametrized J hB
  obtain ⟨_, h₁, hg⟩ := hv.parametrized J hB
  obtain ⟨f, hf'⟩ := hU.parameter_jets J (J.top hB.basis hu.nonzero hu.high).1
  obtain ⟨g, hg'⟩ := hV.parameter_jets J (J.top hB.basis hv.nonzero hv.high).1
  rw [h₀] at hf
  rw [h₁] at hg
  obtain ⟨n, s, s', hn, hr, hz, hz', he, _⟩ := conjugate_branch hf' hg' h₀ h₁ hf hg
  let w := fun t : ℂ => t^n
  have hw : w 0 = 0 := zero_pow hn.ne'
  have hw' (k) : Related σ.toRingEquiv k w w := Related.id.pow _
  have hi {b} (h : MovingConic a Q B b) : ∀ᶠ t in 𝓝 0, component B J.i (b t) ≠ 0 :=
    ((component B J.i).continuous.continuousAt.comp h.analytic.continuousAt).eventually_ne
      (J.top hB.basis h.nonzero h.high).1
  have hm : ∀ᶠ t in 𝓝 0, ∃ c : ℂ, u (w t) = c • v (s t) := by
    filter_upwards [he, (hw ▸ (hw' 0).first.continuousAt.tendsto).eventually (hu.null.and (hi hu)),
      (hz ▸ (hr 0).first.continuousAt.tendsto).eventually (hv.null.and (hi hv))] with t he' h h'
    apply same_ray J hB h.1 h'.1 h.2 h'.2
    exact (mul_comm _ _).trans ((div_eq_div_iff h'.2 h.2).mp he'.symm)
  have hh := (hU.comp hw' hw hw).minors (hV.comp hr hz hz') hm
  exact ⟨n, s, s', hn, hr, hz, hz', hm, hh.mono fun _ h => pull_minors hA h⟩

end
end ZilberPink.Coordinates.FlagJets.Recenter
