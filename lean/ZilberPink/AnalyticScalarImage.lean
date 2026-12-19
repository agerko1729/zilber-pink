import Mathlib.Topology.Algebra.Module.Cardinality
import ZilberPink.FiberCover
import ZilberPink.PatchProjection
import ZilberPink.WeierstrassCoordinates

/-!
# Scalar images of analytic germs

If the scalar image misses values arbitrarily close to the central
value, the map is constant on the germ. Prepare an equation of the
graph in the scalar variable, remove powers of that variable, then
project out a source direction. This reduces the source dimension.
-/

namespace ZilberPink.ComplexGerms

open Coordinates Coordinates.Weierstrass Filter Set
open scoped Topology

variable {d : ℕ}

private theorem monic_step {m : ℕ} (c : Vec (m + 1)) (z : ℂ) :
    monic c z = c 0 + z * monic (Fin.tail c) z := by
  rw [monic, lower_succ, monic, pow_succ']
  ring

/-- Discard factors of the scalar variable until the constant
coefficient is nonzero as a germ. Punctured roots survive. -/
private theorem residual_equation {m : ℕ} {c : Vec d → Vec m}
    (hc : AnalyticAt ℂ c 0) :
    ∃ g : Vec d × ℂ → ℂ, AnalyticAt ℂ g 0 ∧ (∃ᶠ y in 𝓝 0, g (y, 0) ≠ 0) ∧
      ∀ᶠ u in 𝓝 0, u.2 ≠ 0 → monic (c u.1) u.2 = 0 → g u = 0 := by
  induction m with
  | zero =>
    refine ⟨fun _ => 1, analyticAt_const, (Eventually.of_forall fun _ => one_ne_zero).frequently, ?_⟩
    exact Eventually.of_forall fun u _ h => by simp [monic, lower] at h
  | succ m ih =>
    by_cases hz : ∀ᶠ y in 𝓝 0, c y 0 = 0
    · have ht : AnalyticAt ℂ (fun y => Fin.tail (c y)) 0 :=
        analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp hc i.succ
      obtain ⟨g, hg, hn, he⟩ := ih ht
      refine ⟨g, hg, hn, ?_⟩
      filter_upwards [(continuous_fst.tendsto (0 : Vec d × ℂ)).eventually hz, he] with u hu he hne h
      rw [monic_step, hu, zero_add] at h
      exact he hne ((mul_eq_zero.mp h).resolve_left hne)
    refine ⟨fun u => monic (c u.1) u.2, ?_, ?_, Eventually.of_forall fun _ _ h => h⟩
    · apply AnalyticAt.fun_add _ (analyticAt_snd.fun_pow _)
      exact Finset.analyticAt_fun_sum _ fun i _ =>
        ((analyticAt_pi_iff.mp hc i).comp_of_eq analyticAt_fst rfl).fun_mul (analyticAt_snd.fun_pow _)
    · simpa only [monic_step, zero_mul, add_zero] using (not_eventually.mp hz)

private theorem vertical_of_omitted {S : Set (Vec d × ℂ)} (hs : ZerosAt S 0)
    {D : Set ℂ} (hD : D ∉ 𝓝 0) (he : ∀ᶠ u in 𝓝 0, u ∈ S → u.2 ∈ D) :
    Vertical S 0 0 := by
  apply vertical_of_equations hs
  have ht : Tendsto (fun z : ℂ => ((0 : Vec d), z)) (𝓝 0) (𝓝 0) :=
    continuousAt_const.prodMk continuousAt_id
  have hn : ∃ᶠ z in 𝓝 (0 : ℂ), z ∉ D := not_eventually.mp hD
  simpa only [zero_add] using (hn.and_eventually (ht.eventually he)).mono (fun _ h hm => h.1 (h.2 hm))

private theorem residual_direction {g : Vec (d + 1) × ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (hn : ∃ᶠ y in 𝓝 0, g (y, 0) ≠ 0) :
    ∃ e : (Vec d × ℂ) ≃L[ℂ] Vec (d + 1),
      analyticOrderAt (fun z : ℂ => g (e (0, z), 0)) 0 ≠ ⊤ := by
  have h : AnalyticAt ℂ (fun y => g (y, 0)) 0 := hg.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  obtain ⟨r, hr, ha⟩ := Metric.mem_nhds_iff.mp h.eventually_analyticAt
  obtain ⟨y, hy, hy'⟩ := (hn.and_eventually (Metric.ball_mem_nhds _ hr)).exists
  obtain ⟨e, he⟩ := exists_finite_order_coordinates (f := fun y => g (y, 0))
    Metric.isOpen_ball (convex_ball _ _).isPreconnected ha ⟨y, hy', hy⟩
  exact ⟨e, by simpa only [zero_add] using (he 0 (Metric.mem_ball_self hr)).ne⟩

/-- Exchange the scalar and the final source coordinate. -/
private noncomputable def exchange (e : (Vec d × ℂ) ≃L[ℂ] Vec (d + 1)) :
    Vec (d + 1) × ℂ → Vec (d + 1) × ℂ :=
  fun u => (e ((e.symm u.1).1, u.2), (e.symm u.1).2)

private theorem exchange_zero (e : (Vec d × ℂ) ≃L[ℂ] Vec (d + 1)) :
    exchange e 0 = 0 := by simp [exchange, Prod.mk_zero_zero]

private theorem exchange_exchange (e : (Vec d × ℂ) ≃L[ℂ] Vec (d + 1)) (u : Vec (d + 1) × ℂ) :
    exchange e (exchange e u) = u := by simp [exchange]

private theorem analytic_exchange (e : (Vec d × ℂ) ≃L[ℂ] Vec (d + 1)) :
    AnalyticAt ℂ (exchange e) 0 := by
  have h : AnalyticAt ℂ (fun u : Vec (d + 1) × ℂ => e.symm u.1) 0 :=
    (e.symm.toContinuousLinearMap.analyticAt _).comp analyticAt_fst
  exact ((e.toContinuousLinearMap.analyticAt _).comp
    ((analyticAt_fst.comp h).prod analyticAt_snd)).prod (analyticAt_snd.comp h)

/-- The scalar projection of an analytic germ is either locally
constant or covers a neighborhood of the scalar center. -/
theorem eventually_snd_eq_zero_of_omitted {S : Set (Vec d × ℂ)} (hs : ZerosAt S 0)
    {D : Set ℂ} (hD : D ∉ 𝓝 0) (he : ∀ᶠ u in 𝓝 0, u ∈ S → u.2 ∈ D) :
    ∀ᶠ u in 𝓝 0, u ∈ S → u.2 = 0 := by
  induction d with
  | zero =>
    have hv := (vertical_of_omitted hs hD he).isolated
    filter_upwards [(continuous_snd.tendsto (0 : Vec 0 × ℂ)).eventually hv] with u hu hm
    exact hu (by rwa [← Subsingleton.elim u.1 0])
  | succ d ih =>
    obtain ⟨f, hf, hn, hf'⟩ := vertical_of_omitted hs hD he
    obtain ⟨m, c, hc, _, hc'⟩ := prepare_at hf hn
    obtain ⟨g, hg, hgn, hg'⟩ := residual_equation hc
    let T := S ∩ {u | g u = 0}
    have hST : ∀ᶠ u in 𝓝 0, u ∈ S → u.2 ≠ 0 → u ∈ T := by
      filter_upwards [hf', hc', hg'] with u hu hv hw h hne
      exact ⟨h, hw hne (by simpa only [sub_zero] using hv.mp (hu h))⟩
    obtain ⟨e, he'⟩ := residual_direction hg hgn
    let A := exchange e ⁻¹' T
    have hA : ZerosAt A 0 :=
      (hs.inter (ZerosAt.zero hg)).preimage (analytic_exchange e) (exchange_zero e)
    have hV : Vertical A 0 0 := by
      refine ⟨g ∘ exchange e, hg.comp_of_eq (analytic_exchange e) (exchange_zero e), ?_,
        Eventually.of_forall fun _ h => h.2⟩
      simpa only [Function.comp_apply, exchange, map_zero, Prod.fst_zero, Prod.snd_zero, zero_add] using he'
    have ht : Tendsto (exchange e) (𝓝 0) (𝓝 0) := by
      simpa only [exchange_zero] using (analytic_exchange e).continuousAt.tendsto
    have hh : ∀ᶠ u in 𝓝 ((0, 0) : Vec (d + 1) × ℂ), u ∈ A → (e.symm u.1).2 ∈ D :=
      (ht.eventually he).mono fun u hu h => hu h.1
    obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.mp hh
    obtain ⟨I, hi, a, ha⟩ := hV.zero_patch hA hW
    letI := hi
    let B := e ⁻¹' a.projection
    have hB : ZerosAt B 0 := a.zeros.preimage (e.toContinuousLinearMap.analyticAt _) e.map_zero
    have he₀ : Tendsto e (𝓝 0) (𝓝 0) := by simpa using e.continuous.tendsto 0
    have hBD : ∀ᶠ v in 𝓝 0, v ∈ B → v.2 ∈ D := by
      filter_upwards [he₀.eventually hU] with v hv h
      obtain ⟨z, hz, hA⟩ := h
      have h := hUW (show (e v, z) ∈ U ×ˢ W from ⟨hv, ha hz⟩) hA
      simpa using h
    have hzero := ih hB hBD
    have he₀' : Tendsto e.symm (𝓝 0) (𝓝 0) := by simpa using e.symm.continuous.tendsto 0
    have hp : ∀ᶠ u in 𝓝 0, u ∈ A → (exchange e u).2 = 0 := by
      filter_upwards [(continuous_fst.tendsto (0 : Vec (d + 1) × ℂ)).eventually (he₀'.eventually hzero),
        (continuous_snd.tendsto (0 : Vec (d + 1) × ℂ)).eventually a.near] with u hu hw h
      apply hu
      change e (e.symm u.1) ∈ a.projection
      rw [e.apply_symm_apply]
      exact ⟨u.2, hw, h⟩
    filter_upwards [hST, ht.eventually hp] with u hu hv h
    by_contra hne
    have hm : exchange e u ∈ A := by
      change exchange e (exchange e u) ∈ T
      rw [exchange_exchange]
      exact hu h hne
    exact hne (by simpa only [exchange_exchange] using hv hm)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {S : Set E} {x : E} {f : E → ℂ} {D : Set ℂ}

/-- If values of a scalar analytic function on an analytic set germ
lie in a set that is not a neighborhood of the central value, the
function equals its central value on the germ. -/
theorem ZerosAt.eventually_eq_of_omitted (hs : ZerosAt S x) (hf : AnalyticAt ℂ f x)
    (hD : D ∉ 𝓝 (f x)) (he : ∀ᶠ y in 𝓝 x, y ∈ S → f y ∈ D) :
    ∀ᶠ y in 𝓝 x, y ∈ S → f y = f x := by
  let n := Module.finrank ℂ E
  let e : E ≃L[ℂ] Vec n := (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  let k := fun u : Vec n × ℂ => x + e.symm u.1
  have hk : AnalyticAt ℂ k 0 := analyticAt_const.add ((e.symm.toContinuousLinearMap.analyticAt _).comp analyticAt_fst)
  have hk₀ : k 0 = x := by simp [k]
  let A := k ⁻¹' S ∩ {u | f (k u) - f x - u.2 = 0}
  have hA : ZerosAt A 0 :=
    (hs.preimage hk hk₀).inter (ZerosAt.zero (((hf.comp_of_eq hk hk₀).sub analyticAt_const).sub analyticAt_snd))
  let B := {w : ℂ | w + f x ∈ D}
  have hB : B ∉ 𝓝 0 := by
    intro hh
    apply hD
    have ht : Tendsto (fun z : ℂ => z - f x) (𝓝 (f x)) (𝓝 0) := by
      simpa only [sub_self] using (show Continuous (fun z : ℂ => z - f x) by fun_prop).tendsto (f x)
    exact (ht.eventually hh).mono (fun _ h => by simpa [B] using h)
  have hAB : ∀ᶠ u in 𝓝 0, u ∈ A → u.2 ∈ B := by
    have ht : Tendsto k (𝓝 0) (𝓝 x) := by simpa only [hk₀] using hk.continuousAt.tendsto
    filter_upwards [ht.eventually he] with u hu h
    change u.2 + f x ∈ D
    rw [← sub_eq_zero.mp h.2, sub_add_cancel]
    exact hu h.1
  have hzero := eventually_snd_eq_zero_of_omitted hA hB hAB
  let j := fun y => (e (y - x), f y - f x)
  have hj : ContinuousAt j x :=
    (e.continuous.continuousAt.comp (continuousAt_id.sub continuousAt_const)).prodMk
      (hf.continuousAt.sub continuousAt_const)
  have hj₀ : j x = 0 := by simp [j]
  have ht : Tendsto j (𝓝 x) (𝓝 0) := by simpa only [hj₀] using hj.tendsto
  filter_upwards [ht.eventually hzero] with y hy hm
  have hkj : k (j y) = y := by simp [k, j]
  have hmem : j y ∈ A := by
    change k (j y) ∈ S ∧ f (k (j y)) - f x - (f y - f x) = 0
    rw [hkj]
    exact ⟨hm, sub_self _⟩
  exact sub_eq_zero.mp (hy hmem)

/-- A countable local image of a scalar holomorphic map on an analytic
set germ forces constancy on the germ. -/
theorem ZerosAt.eventually_eq_of_countable (hs : ZerosAt S x) (hf : AnalyticAt ℂ f x)
    (hD : D.Countable) (he : ∀ᶠ y in 𝓝 x, y ∈ S → f y ∈ D) :
    ∀ᶠ y in 𝓝 x, y ∈ S → f y = f x := by
  apply hs.eventually_eq_of_omitted hf _ he
  intro hh
  exact (mem_closure_iff_frequently.mp (hD.dense_compl ℂ (f x)))
    (show ∀ᶠ z in 𝓝 (f x), z ∉ Dᶜ from Filter.mem_of_superset hh (fun _ hz h => h hz))

/-- A nonconstant scalar image covers a full neighborhood, even when
the analytic germ in the source is singular. -/
theorem ZerosAt.map_nhdsWithin_of_nonconstant (hs : ZerosAt S x) (hf : AnalyticAt ℂ f x)
    (hn : ∃ᶠ y in 𝓝[S] x, f y ≠ f x) :
    Filter.map f (𝓝[S] x) = 𝓝 (f x) := by
  refine le_antisymm hf.continuousAt.continuousWithinAt ?_
  intro U hU
  by_contra hh
  have he : ∀ᶠ y in 𝓝 x, y ∈ S → f y ∈ U := eventually_nhdsWithin_iff.mp hU
  have hc : ∀ᶠ y in 𝓝[S] x, f y = f x :=
    eventually_nhdsWithin_iff.mpr (hs.eventually_eq_of_omitted hf hh he)
  exact hn (hc.mono (fun _ h => not_not.mpr h))

/-- The countability criterion extends to finite-dimensional targets
by applying it to each linear coordinate. -/
theorem ZerosAt.eventually_eq_of_countable_image {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [FiniteDimensional ℂ F] {g : E → F} {T : Set F}
    (hs : ZerosAt S x) (hg : AnalyticAt ℂ g x) (hT : T.Countable)
    (he : ∀ᶠ y in 𝓝 x, y ∈ S → g y ∈ T) :
    ∀ᶠ y in 𝓝 x, y ∈ S → g y = g x := by
  let e := (Module.finBasis ℂ F).equivFun.toContinuousLinearEquiv
  have ha := (e.toContinuousLinearMap.analyticAt _).comp hg
  have h (i : Fin (Module.finrank ℂ F)) : ∀ᶠ y in 𝓝 x, y ∈ S → e (g y) i = e (g x) i :=
    hs.eventually_eq_of_countable (analyticAt_pi_iff.mp ha i) (hT.image (fun t => e t i))
      (he.mono fun _ h hm => ⟨_, h hm, rfl⟩)
  filter_upwards [eventually_all.mpr h] with y hy hm
  exact e.injective (funext fun i => hy i hm)

end ZilberPink.ComplexGerms
