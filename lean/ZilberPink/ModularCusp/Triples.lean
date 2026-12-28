import ZilberPink.ModularCusp.QuadraticJets
import ZilberPink.ModularCusp.PowerRatios

/-!
# Finiteness from two poles and a torsion power ratio in a modular triple
-/

/-!
## The parameter at a simultaneous pole with unit ratios

A rapidly approaching sequence would contradict the cusp obstruction.
An exponential lower bound on the distance gives an orbit bound for
a parameter on the arithmetic curve. A single pair controls its denominator.
-/

namespace ZilberPink.Legendre.CM.TripleCusp

open Coordinates Filter PoleLimits IncidenceCount
open private TwoPoles.fiber_exp from ZilberPink.BoundaryMatch.DoublePole
open private algebraic_of_bounded_orbit from ZilberPink.ModularCusp.PowerRatios
noncomputable section

variable {B : ModelObj} {hb : B.M.StableOverAlgebraics} {f g h : B.X → ℂ} {m n k l : ℕ}
  (hd : sdim (whole B.X) ≤ 1) (hf : Scalar hb f) (hg : Scalar hb g) (hh : Scalar hb h)
  (fn : ∀ p, f p ≠ 0) (gn : ∀ p, g p ≠ 0) (hn : ∀ p, h p ≠ 0)
  (hm : 0 < m) (hn' : 0 < n) (hk : 0 < k) (hl : 0 < l)

private def distance (x y z : ℂ) (m n k l : ℕ) : ℝ :=
  max (max ‖x⁻¹‖ ‖y⁻¹‖) (max ‖z⁻¹‖ (max ‖y^n/x^m-1‖ ‖z^l/x^k-1‖))

private def size (M N : ℕ) := 1 + Real.log (↑(max M N) : ℝ)

private theorem one_le {M N : ℕ} (hM : 0 < M) : 1 ≤ size M N :=
  le_add_of_nonneg_right (Real.log_nonneg (Nat.one_le_cast.mpr (hM.trans_le (le_max_left ..))))

include hd hf hg hh fn gn hn hm hn' hk hl in
private theorem unity_gap :
    ∃ (C : ℝ) (s : ℕ), 1 ≤ C ∧ ∀ (p : B.X) (σ : ℂ ≃+* ℂ) {M N : ℕ}, 0 < M → 0 < N →
      Correspondence M (σ (f p)) (σ (g p)) → Correspondence N (σ (f p)) (σ (h p)) →
      ¬Correspondence (m*n) (σ (f p)) (σ (g p)) → ¬Correspondence (k*l) (σ (f p)) (σ (h p)) →
      ¬Correspondence ((n*k)*(m*l)) (σ (g p)) (σ (h p)) →
      1 ≤ Real.exp (C * size M N ^ s) * distance (σ (f p)) (σ (g p)) (σ (h p)) m n k l := by
  by_contra! he
  choose w σ M N hM hN e₁ e₂ h₁ h₂ h₃ e using fun i : ℕ => he (max i 1) i (le_max_right ..)
  let a i := size (M i) (N i)
  let d i := distance (σ i (f (w i))) (σ i (g (w i))) (σ i (h (w i))) m n k l
  have hpos i : 0 < d i :=
    ((norm_pos_iff.mpr (inv_ne_zero ((map_ne_zero (σ i)).mpr (fn (w i))))).trans_le
      (le_max_left ..)).trans_le (le_max_left ..)
  have ha i : 1 ≤ a i := one_le (hM i)
  have he' (i : ℕ) : Real.exp (i * a i ^ i) < (d i)⁻¹ := by
    rw [←one_div, lt_div_iff₀ (hpos i)]
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg (zero_le_one.trans (ha i)) _)))
      (hpos i).le).trans_lt (e i)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hv : Rapid U a d := by
    intro C s
    simpa only [inv_inv] using ((rapid_sequence a _ ha he') C s).mono_left (Ultrafilter.of_le _)
  have hq (z : ℕ → ℂ) (hz : ∀ i, ‖z i‖ ≤ d i) : Rapid U a (fun i => ‖z i‖) :=
    hv.mono (.of_forall fun _ => norm_nonneg _) (.of_forall hz)
  refine no_triple hd hf hg hh fn gn hn hm hn' hk hl U w σ M N
    (.of_forall fun i => ⟨hM i, hN i, e₁ i, e₂ i, h₁ i, h₂ i, h₃ i⟩) ?_ ?_ ?_ ?_ ?_
  · exact hq _ (fun _ => (le_max_left ..).trans (le_max_left ..))
  · exact hq _ (fun _ => (le_max_right ..).trans (le_max_left ..))
  · exact hq _ (fun _ => (le_max_left ..).trans (le_max_right ..))
  · exact hq _ (fun _ => ((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..))
  exact hq _ (fun _ => ((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..))

include hd hf hg hh fn gn hn hm hn' hk hl in
open Precision.LineApprox in
/-- Polynomial logarithmic height bound for a parameter detecting the
five limits. The constants do not depend on the number field. -/
theorem unity_parameter {X Y Z U V : Fiber} (hX : ∀ i, X.a i = 0) (hY : ∀ i, Y.a i = 0)
    (hZ : ∀ i, Z.a i = 0) (hU : ∀ i, U.a i = 1) (hV : ∀ i, V.a i = 1) :
    ∃ (A : ℝ) (s : ℕ), 0 ≤ A ∧ ∀ (p : B.X) {t : ℂ} {M N : ℕ}, 0 < M → 0 < N →
      Correspondence M (f p) (g p) → Correspondence N (f p) (h p) →
      ¬Correspondence (m*n) (f p) (g p) → ¬Correspondence (k*l) (f p) (h p) →
      ¬Correspondence ((n*k)*(m*l)) (g p) (h p) →
      X.On t (f p)⁻¹ → Y.On t (g p)⁻¹ → Z.On t (h p)⁻¹ →
      U.On t ((g p)^n/(f p)^m) → V.On t ((h p)^l/(f p)^k) →
      IsAlgebraic ℚ t ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (w : K), (w:ℂ) = t →
        absoluteHeight w ≤ A * (1 + Real.log (↑(max M N) : ℝ))^s := by
  obtain ⟨C, s, hC, hgap⟩ := unity_gap hd hf hg hh fn gn hn hm hn' hk hl
  obtain ⟨Cx, hx, fx⟩ := TwoPoles.fiber_exp isAlgebraic_zero X hX
  obtain ⟨Cy, _, fy⟩ := TwoPoles.fiber_exp isAlgebraic_zero Y hY
  obtain ⟨Cz, _, fz⟩ := TwoPoles.fiber_exp isAlgebraic_zero Z hZ
  obtain ⟨Cu, _, fu⟩ := TwoPoles.fiber_exp isAlgebraic_one U hU
  obtain ⟨Cv, _, fv⟩ := TwoPoles.fiber_exp isAlgebraic_one V hV
  let W := max (max Cx Cy) (max Cz (max Cu Cv))
  have hW : 1 ≤ W := hx.trans ((le_max_left ..).trans (le_max_left ..))
  obtain ⟨D, d, hD, hden⟩ := Fiber.denominator_unity X Y U hm hn' hX hY hU
  have hD' : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hD)
  refine ⟨Real.log D + d + W*C, s+1, by positivity, ?_⟩
  intro p t M N hM hN ex ey h₁ h₂ h₃ xt yt zt ut vt
  let L := size M N
  have hL : 1 ≤ L := one_le hM
  have hE : 1 ≤ C * L^s := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hL)
  have he {A : ℝ} (hA : A ≤ W) : Real.exp (A * (C * L^s)) ≤ Real.exp (W*C * L^(s+1)) := by
    rw [Real.exp_le_exp, ←mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hA (by positivity))
      (pow_le_pow_right₀ hL (Nat.le_succ s)) (by positivity) (by positivity)
  have hbound (σ : ℂ ≃+* ℂ) : ‖σ t‖ ≤ Real.exp (W*C * L^(s+1)) := by
    have hnmap {a b : ℂ} {r : ℕ} (hr : 0 < r) (hn : ¬Correspondence r a b) :
        ¬Correspondence r (σ a) (σ b) := fun e => hn (by simpa using e.map hr σ.symm)
    have hd := hgap p σ hM hN (ex.map hM σ) (ey.map hN σ)
      (hnmap (by positivity) h₁) (hnmap (by positivity) h₂) (hnmap (by positivity) h₃)
    simp only [distance, mul_max_of_nonneg _ _ (Real.exp_nonneg _), le_max_iff] at hd
    rcases hd with (h | h) | (h | h | h)
    · exact (fx σ hE xt (by simpa using h)).trans (he (by simp [W]))
    · exact (fy σ hE yt (by simpa using h)).trans (he (by simp [W]))
    · exact (fz σ hE zt (by simpa using h)).trans (he (by simp [W]))
    · exact (fu σ hE ut (by simpa using h)).trans (he (by simp [W]))
    exact (fv σ hE vt (by simpa using h)).trans (he (by simp [W]))
  have ht := algebraic_of_bounded_orbit hbound
  refine ⟨ht, fun K _ w hw => ?_⟩
  have hℤ := hden ht hM (fn p) (gn p) xt yt ut ex h₁
  rw [←hw] at hℤ hbound
  have hm' : Real.log (M:ℝ) ≤ L := (Real.log_le_log (by positivity)
    (Nat.cast_le.mpr (le_max_left M N))).trans (le_add_of_nonneg_left zero_le_one)
  have hL' : L ≤ L^(s+1) := by simpa using pow_le_pow_right₀ hL (Nat.succ_pos s)
  refine (height_of_orbit K w (mul_pos hD (pow_pos hM _)) hℤ (by positivity : 0 ≤ W*C * L^(s+1)) hbound).trans ?_
  rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, add_mul, add_mul]
  exact add_le_add_left (add_le_add (le_mul_of_one_le_right hD' (hL.trans hL'))
    (mul_le_mul_of_nonneg_left (hm'.trans hL') (by positivity))) _

end
end ZilberPink.Legendre.CM.TripleCusp

/-!
## Curves with a torsion power ratio at a pole

At a simultaneous pole, normalize the second leading coefficient
along an ultrafilter. For infinite multiplicative order use the mixed
case. For limit one discard the three fixed matches before applying
the height bound.
-/

namespace ZilberPink.Legendre.CM.PoleLimits

open Coordinates Filter Node.HeckeTarget
open scoped Topology
open private exists_detector from ZilberPink.PoleCurve.Parameter
noncomputable section

/-- One parameter with finite fibers detecting five specified limits. -/
theorem exists_parameter_five {B : ModelObj} {hb : B.M.StableOverAlgebraics}
    (hd : sdim (whole B.X) ≤ 1) {s f g h j : B.X → ℂ}
    (hs : Scalar hb s) (hf : Scalar hb f) (hg : Scalar hb g) (hh : Scalar hb h) (hj : Scalar hb j)
    (hne : ∀ p, s p ≠ 0) {a b c d : Coeff} (l : Filter B.X) [l.NeBot] (hs' : Tendsto s l (𝓝 0))
    (hf' : Tendsto f l (𝓝 (a:ℂ))) (hg' : Tendsto g l (𝓝 (b:ℂ)))
    (hh' : Tendsto h l (𝓝 (c:ℂ))) (hj' : Tendsto j l (𝓝 (d:ℂ))) :
    ∃ (t : B.X → ℂ) (X Y Z U V : Fiber), (∀ w, {p | t p = w}.Finite) ∧
      (∀ i, X.a i = 0) ∧ (∀ i, Y.a i = (a:ℂ)) ∧ (∀ i, Z.a i = (b:ℂ)) ∧
      (∀ i, U.a i = (c:ℂ)) ∧ (∀ i, V.a i = (d:ℂ)) ∧
      ∀ p, X.On (t p) (s p) ∧ Y.On (t p) (f p) ∧ Z.On (t p) (g p) ∧ U.On (t p) (h p) ∧ V.On (t p) (j p) := by
  obtain ⟨q, hq, hq'⟩ := compress hd hs hf hg hne a b
  obtain ⟨r, hr, hr'⟩ := compress hd hs hh hj hne c d
  obtain ⟨v, hv, hv'⟩ := compress hd hs hq hr hne 0 0
  have hv₀ := (hv' l hs').mpr ⟨(hq' l hs').mpr ⟨hf', hg'⟩, (hr' l hs').mpr ⟨hh', hj'⟩⟩
  obtain ⟨t, ht, hdet⟩ := exists_detector hd hs hv hne hs' hv₀
  obtain ⟨X, hX, hX'⟩ := hdet s hs 0 (fun _ _ h _ => h)
  obtain ⟨Y, hY, hY'⟩ := hdet f hf a (fun u _ h e => ((hq' u h).mp ((hv' u h).mp e).1).1)
  obtain ⟨Z, hZ, hZ'⟩ := hdet g hg b (fun u _ h e => ((hq' u h).mp ((hv' u h).mp e).1).2)
  obtain ⟨U, hU, hU'⟩ := hdet h hh c (fun u _ h e => ((hr' u h).mp ((hv' u h).mp e).2).1)
  obtain ⟨V, hV, hV'⟩ := hdet j hj d (fun u _ h e => ((hr' u h).mp ((hv' u h).mp e).2).2)
  exact ⟨t, X, Y, Z, U, V, ht, hX, hY, hZ, hU, hV, fun p => ⟨hX' p, hY' p, hZ' p, hU' p, hV' p⟩⟩

end
end ZilberPink.Legendre.CM.PoleLimits

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Factors DisjointCusp TriangleCusp AffineLine ModelObj IncidenceCount Filter
open ConjugateCount CM.PoleLimits CM.Node.HeckeTarget
open scoped Topology
open private extend_parameter from ZilberPink.BoundaryMatch.Finiteness
open private finite_of_two_indices from ZilberPink.BoundaryMatch.SharedPole
open private open_at_contact from ZilberPink.BoundaryMatch.DoublePole
noncomputable section

private theorem finite_three_poles
    {Y : Subvariety (power 3).X} {i j u : Fin 3} {m n : ℕ}
    (hd : sdim Y ≤ 1)
    (hij : i ≠ j) (hiu : i ≠ u) (hju : j ≠ u)
    {f : Filter (power 3).X} [f.NeBot] (hy : ∀ᶠ p in f, p ∈ (Y : Set (power 3).X)) (hm : 0 < m) (hn : 0 < n)
    (hi : Tendsto (fun p => ‖invariant p i‖) f atTop) (hj : Tendsto (fun p => ‖invariant p j‖) f atTop)
    (hu : Tendsto (fun p => ‖invariant p u‖) f atTop)
    (h₁ : Tendsto (fun p => invariant p j ^ n / invariant p i ^ m) f (𝓝 1)) :
    (optima (TriangleCusp.joint 3).V.data.e (inside (Y : Set (power 3).X))).Finite := by
  by_cases ha : Chow.DefinedOverAlgebraics (power 3).M.chow (Y : Set (power 3).X)
  swap
  · exact cube_finite_nonarithmetic Y ha
  apply finite_triple_of_ordinary hd
  intro hd₁ hr hmove
  obtain ⟨T, ht, hi', hj', hu'⟩ := open_at_contact hd (hmove u) isAlgebraic_zero ha hy hi hj
  letI := ht
  let L := Ultrafilter.of (comap T.val f)
  have hg : Tendsto T.val (L : Filter T.obj.X) f := tendsto_comap.mono_left (Ultrafilter.of_le _)
  have hd' := T.dimension.le.trans hd
  let a (r : Fin 3) (p : T.obj.X) := invariant (T.val p) r
  have hf (r : Fin 3) : Scalar T.stable (a r) := by
    have h : Scalar (DisjointCusp.stable 3) (fun x => invariant x r) :=
      ⟨regular_jMap.comp (origin.slot_regular line 3 r), fun σ x => invariant_act σ x r⟩
    exact h.restrict T
  have hrel : Related L (a i) (a u) := by
    obtain ⟨P, hP, he⟩ := (hf i).relation (hf u) hd'
    exact ⟨P, hP, .of_forall he⟩
  obtain ⟨k, l, hk, hl, R, hR, _, he, h₂⟩ := hrel.balance_normalized (hi.comp hg) (hu.comp hg)
  rcases he with rfl | hI
  swap
  · have h : MixedPole Y i j u :=
      ⟨map T.val (L : Filter T.obj.X), R, m, n, k, l, inferInstance,
        eventually_map.mpr (hg.eventually hy), hm, hn, hk, hl,
        hi.mono_left hg, hj.mono_left hg, hu.mono_left hg, h₁.mono_left hg, tendsto_map'_iff.mpr h₂, hR, hI⟩
    exact (ordinary_triples_iff_complex hd₁ hr hmove).mp (h.finite_triple hd hij)
  have hv (r : Fin 3) (b c : ℕ) : Scalar T.stable (fun p => a r p ^ c / a i p ^ b) := by
    simpa only [div_eq_mul_inv] using ((hf r).pow c).mul (((hf i).pow b).inv (fun p => pow_ne_zero _ (hi' p)))
  have hinv {r : Fin 3} (h : Tendsto (fun p => ‖invariant p r‖) f atTop) :
      Tendsto (fun p => (a r p)⁻¹) (L : Filter T.obj.X) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [a, norm_inv, Function.comp_def] using tendsto_inv_atTop_zero.comp (h.comp hg)
  obtain ⟨s, X, W, Z, U, V, hfin, hX, hW, hZ, hU, hV, he⟩ :=
    exists_parameter_five hd' ((hf i).inv hi') ((hf j).inv hj') ((hf u).inv hu') (hv j m n) (hv u k l)
      (fun p => inv_ne_zero (hi' p)) (a := 0) (b := 0) (c := 1) (d := 1) L
      (hinv hi) (hinv hj) (hinv hu) (h₁.comp hg) h₂
  obtain ⟨t, ht', he'⟩ := extend_parameter T hd s hfin
  obtain ⟨P, hP, hp⟩ := W.auxiliary_relation hW
  obtain ⟨A, b, hA, hbound⟩ := CM.TripleCusp.unity_parameter hd' (hf i) (hf j) (hf u) hi' hj' hu' hm hn hk hl hX hW hZ hU hV
  let E := {p ∈ (Y : Set (power 3).X) | t p = 0 ∨
    CM.Correspondence (m*n) (invariant p i) (invariant p j) ∨
    CM.Correspondence (k*l) (invariant p i) (invariant p u) ∨
    CM.Correspondence ((n*k)*(m*l)) (invariant p j) (invariant p u)}
  have hE : E.Finite := by
    apply ((ht' 0).union ((bounded_matches hd hij hr (m*n)).union
      ((bounded_matches hd hiu hr (k*l)).union (bounded_matches hd hju hr ((n*k)*(m*l)))))).subset
    rintro p ⟨hy, h | h | h | h⟩
    · exact .inl ⟨hy, h⟩
    · exact .inr (.inl ⟨hy, m*n, by positivity, le_rfl, h⟩)
    · exact .inr (.inr (.inl ⟨hy, k*l, by positivity, le_rfl, h⟩))
    exact .inr (.inr (.inr ⟨hy, (n*k)*(m*l), by positivity, le_rfl, h⟩))
  let S := ordinaryTriples Y \ E
  have hS : S ⊆ DisjointCusp.below (TriangleCusp.joint 3).V Y :=
    fun _ hx => ordinaryTriples_subset hd hr hx.1
  have hnz (p) (h : p ∈ S) : t p ≠ 0 := fun ht => h.2 ⟨h.1.1, .inl ht⟩
  have hb (p) (h : p ∈ S) {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
      (e₁ : CM.Correspondence M (invariant p i) (invariant p j))
      (e₂ : CM.Correspondence N (invariant p i) (invariant p u)) :
      IsAlgebraic ℚ (t p) ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (w : K), (w:ℂ) = t p →
        Precision.LineApprox.absoluteHeight w ≤ A * (1 + Real.log (↑(max M N) : ℝ))^b := by
    obtain ⟨q, rfl, hq⟩ := (he' p h.1.1).resolve_left (hnz p h)
    rw [hq]
    obtain ⟨xt, yt, zt, ut, vt⟩ := he q
    exact hbound q hM hN e₁ e₂ (fun e => h.2 ⟨h.1.1, .inr (.inl e)⟩)
      (fun e => h.2 ⟨h.1.1, .inr (.inr (.inl e))⟩)
      (fun e => h.2 ⟨h.1.1, .inr (.inr (.inr e))⟩) xt yt zt ut vt
  have hfin : S.Finite := by
    refine finite_of_two_indices hd (hmove j) hS t
      (fun w => (ht' w).subset (fun _ h => ⟨h.1.1.1, h.2⟩)) hP ?_
      (fun _ h => h.1.2.2 i j) (fun _ h => h.1.2.2 i u) ?_ hA b
      (fun p h _ _ hM hN e₁ e₂ => (hb p h hM hN e₁ e₂).2)
    · intro p h
      obtain ⟨q, rfl, hq⟩ := (he' p h.1.1).resolve_left (hnz p h)
      exact hp (hj' q) (hnz _ h) (by rw [hq]; exact (he q).2.1)
    intro p h
    obtain ⟨M, hM, e₁⟩ := h.1.2.2 i j
    obtain ⟨N, hN, e₂⟩ := h.1.2.2 i u
    exact ⟨algebraic_invariant_below hd ha (hS h) j, algebraic_invariant_below hd ha (hS h) i,
      (hb p h hM hN e₁ e₂).1⟩
  exact (hE.union hfin).subset (fun p hp => (em (p ∈ E)).imp_right (fun h => ⟨hp, h⟩))

private theorem diverges_or_converges {I : Type} (U : Ultrafilter I) (z : I → ℂ) :
    Tendsto (fun i => ‖z i‖) U atTop ∨ ∃ c : ℂ, Tendsto z U (𝓝 c) := by
  by_cases h : ∃ b : ℝ, ∀ᶠ i in (U : Filter I), ‖z i‖ ≤ b
  · exact .inr (bounded_limit h.choose_spec)
  refine .inl (tendsto_atTop.mpr fun b => ?_)
  exact (Ultrafilter.eventually_not.mpr (not_exists.mp h b)).mono fun _ h => le_of_not_ge h

/-- One divergent invariant and a power ratio tending to one.
There is no condition on the remaining coordinates. -/
def UnityPole {d : ℕ} (Y : Subvariety (power d).X) (i j : Fin d) : Prop :=
  ∃ (f : Filter (power d).X) (m n : ℕ), f.NeBot ∧
    (∀ᶠ p in f, p ∈ (Y : Set (power d).X)) ∧ 0 < m ∧ 0 < n ∧
    Tendsto (fun p => ‖invariant p i‖) f atTop ∧
    Tendsto (fun p => invariant p j ^ n / invariant p i ^ m) f (𝓝 1)

theorem UnityPole.of_torsion {d : ℕ} {Y : Subvariety (power d).X} {i j : Fin d}
    {f : Filter (power d).X} [f.NeBot] (hy : ∀ᶠ p in f, p ∈ (Y : Set (power d).X))
    (hi : Tendsto (fun p => ‖invariant p i‖) f atTop) {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hr : 0 < r) {c : ℂ} (hc : c^r = 1)
    (he : Tendsto (fun p => invariant p j ^ n / invariant p i ^ m) f (𝓝 c)) : UnityPole Y i j := by
  refine ⟨f, m*r, n*r, inferInstance, hy, mul_pos hm hr, mul_pos hn hr, hi, ?_⟩
  simpa only [hc, div_pow, pow_mul] using he.pow r

/-- A torsion power ratio at a pole
of two distinct slots suffices for all optima on the complex curve. -/
theorem UnityPole.finite_triple {Y : Subvariety (power 3).X} {i j : Fin 3}
    (h : UnityPole Y i j) (hd : sdim Y ≤ 1) (hij : i ≠ j) :
    (optima (TriangleCusp.joint 3).V.data.e (inside (Y : Set (power 3).X))).Finite := by
  obtain ⟨f, m, n, hf, hy, hm, hn, hi, he⟩ := h
  letI := hf
  let U := Ultrafilter.of f
  have hU : (U : Filter (power 3).X) ≤ f := Ultrafilter.of_le _
  have hY := hy.filter_mono hU
  have hx := hi.mono_left hU
  have h₁ := he.mono_left hU
  have hj : Tendsto (fun p => ‖invariant p j‖) U atTop := by
    rcases diverges_or_converges U (fun p => invariant p j) with hj | ⟨b, hb⟩
    · exact hj
    have h₀ : Tendsto (fun p => (invariant p i)⁻¹) U (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simpa only [norm_inv, Function.comp_def] using tendsto_inv_atTop_zero.comp hx
    have hlim : Tendsto (fun p => invariant p j ^ n / invariant p i ^ m) U (𝓝 0) := by
      simpa only [div_eq_mul_inv, inv_pow, zero_pow hm.ne', mul_zero] using (hb.pow n).mul (h₀.pow m)
    exact (one_ne_zero (tendsto_nhds_unique h₁ hlim)).elim
  obtain ⟨u, hiu, hju⟩ := (show ∀ i j : Fin 3, ∃ u : Fin 3, i ≠ u ∧ j ≠ u by decide) i j
  rcases diverges_or_converges U (fun p => invariant p u) with hu | ⟨b, hu⟩
  · exact finite_three_poles hd hij hiu hju hY hm hn hx hj hu h₁
  by_cases hb : b ∈ Andre.singular
  · exact finite_triple_of_two_poles_cm hd hij hY hx hj hu hb
  have hp : SharedPole Y i j u := ⟨U, b, m, n, inferInstance, hY, hm, hn, hx, hj, hu, h₁, hb⟩
  exact hp.finite_triple hd hij

end
end ZilberPink.Legendre.ModularValuation

/-!
## Torsion power ratios in invariant coordinates

For a curve in the invariant cube, the condition involves just two
coordinates. It passes to every dominant lift. Nondominant lifts
have dimension zero.
-/

namespace ZilberPink.Legendre.ModularValuation

open Set Filter Topology Coordinates TriangleCusp DisjointCusp Factors
open HeckeExcess.Orbit (jClasses)
open private HeckeExcess.Orbit.nondense_classes from ZilberPink.ModularIndices.Generic
noncomputable section

/-- Along the curve, one invariant diverges and a power ratio
with another tends to one. -/
def JUnityPole (C : Subvariety (target 3).X) : Prop :=
  ∃ (i j : Fin 3) (l : Filter (target 3).X) (m n : ℕ), i ≠ j ∧ l.NeBot ∧
    (∀ᶠ p in l, p ∈ (C : Set (target 3).X)) ∧ 0 < m ∧ 0 < n ∧
    Tendsto (fun p => ‖tupleJ p i‖) l atTop ∧
    Tendsto (fun p => tupleJ p j ^ n / tupleJ p i ^ m) l (𝓝 1)

variable {C : Subvariety (target 3).X}

theorem JUnityPole.of_torsion {i j : Fin 3} (hij : i ≠ j) {l : Filter (target 3).X} [l.NeBot]
    (hy : ∀ᶠ p in l, p ∈ (C : Set (target 3).X)) (hi : Tendsto (fun p => ‖tupleJ p i‖) l atTop)
    {m n r : ℕ} (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) {c : ℂ} (hc : c^r = 1)
    (he : Tendsto (fun p => tupleJ p j ^ n / tupleJ p i ^ m) l (𝓝 c)) : JUnityPole C := by
  refine ⟨i, j, l, m*r, n*r, hij, inferInstance, hy, mul_pos hm hr, mul_pos hn hr, hi, ?_⟩
  simpa only [hc, div_pow, pow_mul] using he.pow r

/-- Includes lifts of points and curves, with no independence condition. -/
theorem JUnityPole.finite_over (h : JUnityPole C)
    (hd : sdim C ≤ 1) {Y : Subvariety (power 3).X}
    (hy : (Y : Set (power 3).X) ⊆ invariants 3 ⁻¹' (C : Set (target 3).X)) :
    (optima (TriangleCusp.joint 3).V.data.e (inside (Y : Set (power 3).X))).Finite := by
  classical
  let g := regular_invariants 3
  have hY : g.imageClosure Y ≤ C := closure_minimal (image_subset_iff.mpr hy) C.isClosed
  have hd' := g.dimension_of_finite_fiberIn Y (fun x => (finite_invariants 3 x).subset inter_subset_right)
  by_cases he : g.imageClosure Y = C
  swap
  · have hl := sdim_strictMono (target 3).smooth.1 (lt_of_le_of_ne hY he)
    exact finite_of_dim_lt_one (TriangleCusp.joint 3).V (by omega)
  obtain ⟨i, j, l, m, n, hij, hl, hc, hm, hn, hi, hr⟩ := h
  letI := hl
  rw [he] at hd'
  have hfin := g.finite_omitted_of_image_dim Y (he.symm ▸ hd)
  rw [he] at hfin
  obtain ⟨K, hK⟩ := (hfin.image (fun x => ‖tupleJ x i‖)).bddAbove
  let f := fun x => if h : x ∈ invariants 3 '' (Y : Set (power 3).X) then h.choose
    else Classical.arbitrary (power 3).X
  have hf : ∀ᶠ x in l, f x ∈ (Y : Set (power 3).X) ∧ invariant (f x) = tupleJ x := by
    filter_upwards [hc, hi.eventually (eventually_gt_atTop K)] with x hx hk
    have hm : x ∈ invariants 3 '' (Y : Set (power 3).X) :=
      by_contra fun hn => hk.not_ge (hK ⟨x, ⟨hx, hn⟩, rfl⟩)
    rw [show f x = hm.choose from dif_pos hm]
    exact ⟨hm.choose_spec.1, (tupleJ_into _).symm.trans (congrArg tupleJ hm.choose_spec.2)⟩
  have h : UnityPole Y i j := by
    refine ⟨map f l, m, n, inferInstance, eventually_map.mpr (hf.mono fun _ h => h.1), hm, hn, ?_, ?_⟩
    · exact tendsto_map'_iff.mpr (hi.congr' (hf.mono fun x hx => congrArg norm (congrFun hx.2.symm i)))
    exact tendsto_map'_iff.mpr (hr.congr' (hf.mono fun x hx =>
      congrArg (fun v : Fin 3 → ℂ => v j ^ n / v i ^ m) hx.2.symm))
  exact h.finite_triple (by omega) hij

/-- With a full tuple somewhere on the curve, only finitely many
points have at most one non-CM isogeny class. -/
theorem JUnityPole.finite_classes (h : JUnityPole C)
    (hd : sdim C ≤ 1) (hg : ∃ y ∈ (C : Set (target 3).X), (jClasses y).ncard = 3) :
    {y ∈ (C : Set (target 3).X) | (jClasses y).ncard ≤ 1}.Finite := by
  have hn := HeckeExcess.Orbit.nondense_classes C hg fun Y he =>
    Variation.boundsDrops_of_finite (h.finite_over hd (image_subset_iff.mp (he ▸ subset_closure)))
  apply ((target 3).M.finite_proper_curve hd isClosed_closure hn.le hn.not_ge).subset
  rintro y ⟨hy, hr⟩
  exact subset_closure ⟨hy, by omega⟩

/-- The source may have arbitrary dimension and the invariant map
need not be dominant. -/
theorem JUnityPole.modular (h : JUnityPole C)
    (hd : sdim C ≤ 1) {S : ModelObj} {r : ℕ} {V : Variation S.M r} (U : Fin 3 → UpperCharts S.M)
    (hr : ∀ x, V.pointOrbitRank x = (classes (fun i => (U i).value x x)).ncard)
    (hc : ∀ x, jValues U x ∈ (C : Set (target 3).X)) : Variation.PullbackZilberPink (A:=S) V :=
  V.pullbackZilberPink_iff.mpr (fun _ hA => finite_modular_input U hr hA (fun x _ => hc x)
    (fun x _ => (V.domain_isGreatest (whole S.X)).2 ⟨x, mem_univ _, rfl⟩)
    (fun _ hy _ => h.finite_over hd hy))

end
end ZilberPink.Legendre.ModularValuation
