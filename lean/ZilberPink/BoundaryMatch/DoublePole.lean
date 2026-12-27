import ZilberPink.BoundaryMatch.CuspJets
import ZilberPink.BoundaryMatch.QuadraticCenters
import ZilberPink.BoundaryMatch.SharedPole
import ZilberPink.ModularIndices.Generic

/-!
# Finiteness for a modular triple with two poles and a CM limit

The local archimedean estimates control a parameter in every
embedding. Integrality of the CM center deals with the finite places.
The final results work in Legendre and invariant coordinates.
For the classical result see Papas, arXiv:2402.09487, Theorem 1.5.
-/

namespace ZilberPink.Legendre.CM.TwoPoles
open PoleLimits Filter Topology Coordinates Node.HeckeTarget
noncomputable section

/-- A sequence of isogenies out of a common source is allowed to use
different complex embeddings at different indices. -/
structure MarkedMatch {T : Type} (x y z : T → ℂ) (m n : ℕ) where
  p : T
  σ : ℂ ≃+* ℂ
  M : ℕ
  N : ℕ
  hM : 0 < M
  hN : 0 < N
  h₁ : Correspondence M (z p) (x p)
  h₂ : Correspondence N (z p) (y p)
  hex : ¬Correspondence (m*n) (x p) (y p)

theorem singular_image {b : ℂ} (hb : b ∈ Andre.singular) (σ : ℂ ≃+* ℂ) :
    σ b ∈ Andre.singular := by
  by_contra h
  exact ordinary_conjugate h σ.symm (by simpa)

namespace MarkedMatch

variable {T : Type} {x y z : T → ℂ} {m n : ℕ}
    (s : MarkedMatch x y z m n)

abbrev X := s.σ (x s.p)
abbrev Y := s.σ (y s.p)
abbrev Z := s.σ (z s.p)
def logSize := 1 + Real.log (↑(max s.M s.N) : ℝ)

def distance (b Λ : ℂ) :=
  max (max ‖s.X⁻¹‖ ‖s.Y⁻¹‖) (max ‖s.Z - s.σ b‖ ‖s.Y^n/s.X^m - s.σ Λ‖)

theorem one_le : 1 ≤ s.logSize :=
  le_add_of_nonneg_right (Real.log_nonneg (Nat.one_le_cast.mpr (s.hM.trans_le (le_max_left ..))))

theorem pos {b Λ : ℂ} (hx : ∀ p, x p ≠ 0) : 0 < s.distance b Λ :=
  ((norm_pos_iff.mpr (inv_ne_zero ((map_ne_zero s.σ).mpr (hx s.p)))).trans_le
    (le_max_left ..)).trans_le (le_max_left ..)

variable (U : Ultrafilter (MarkedMatch x y z m n))

theorem nonunity {b Λ : ℂ} (hb : b ∈ Andre.singular) (hΛ : IsAlgebraic ℚ Λ)
    (hnz : Λ ≠ 0) (hi : ∀ k : ℕ, 0 < k → Λ^k ≠ 1)
    (hx : ∀ p, x p ≠ 0) (hy : ∀ p, y p ≠ 0) :
    ¬ Rapid (U : Filter (MarkedMatch x y z m n)) logSize (fun i => i.distance b Λ) := by
  intro hr
  obtain ⟨τ, ht⟩ := fixed_algebraic U σ (singular_alg hb)
  obtain ⟨ρ, hp⟩ := fixed_algebraic U σ hΛ
  have he (k) (hk : 0 < k) : ρ Λ ^ k ≠ 1 := by
    simpa using ρ.injective.ne (hi k hk)
  have hc : IsAlgebraic ℚ (ρ Λ) := IsAlgebraic.algHom ρ.toRingHom.toRatAlgHom hΛ
  obtain ⟨C, _, hC⟩ := separation_nonunity (singular_image hb τ) hc ((map_ne_zero ρ).mpr hnz) he m n
  obtain ⟨i, ⟨ei, ep⟩, h⟩ := ((ht.and hp).and ((hr C 72).eventually (gt_mem_nhds zero_lt_one))).exists
  have hd := hC ((map_ne_zero i.σ).mpr (hx i.p)) ((map_ne_zero i.σ).mpr (hy i.p))
    i.hM i.hN (i.h₁.map i.hM i.σ) (i.h₂.map i.hN i.σ)
  rw [←ei, ←ep] at hd
  exact h.not_ge hd

end MarkedMatch
end
end ZilberPink.Legendre.CM.TwoPoles

namespace ZilberPink.Legendre.CM.TwoPoles
open Set PoleLimits IncidenceCount Coordinates
noncomputable section

private theorem fiber_exp {b : ℂ} (hb : IsAlgebraic ℚ b) (F : Fiber)
    (hF : ∀ i, F.a i = b) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (σ : ℂ ≃+* ℂ) {t x : ℂ} {L : ℝ}, 1 ≤ L → F.On t x →
      1 ≤ Real.exp L * ‖σ (x-b)‖ → ‖σ t‖ ≤ Real.exp (A * L) := by
  obtain ⟨U, hU, hu⟩ := F.away (fun i => (hF i).symm ▸ hb)
  refine ⟨U + F.m, hU.trans (le_add_of_nonneg_right (by positivity)), ?_⟩
  intro σ t x L hL he hd
  have ht := Real.one_le_exp (zero_le_one.trans hL)
  refine (le_max_left _ 1).trans ((hu σ he ht (fun i => by rw [hF i]; exact hd)).trans ?_)
  rw [add_mul, Real.exp_add, Real.exp_nat_mul]
  refine mul_le_mul_of_nonneg_right ((le_mul_of_one_le_right (by positivity) hL).trans ?_) (by positivity)
  linarith only [Real.add_one_le_exp (U * L)]

end
end ZilberPink.Legendre.CM.TwoPoles

namespace ZilberPink.Legendre.CM.TwoPoles
open PoleLimits Filter Topology Coordinates Node Node.HeckeTarget
noncomputable section

namespace MarkedMatch

/-- The ramification exponent may depend on the embedding of the CM
center. Fix that center on the ultrafilter before selecting the exponent. -/
theorem unity {B : ModelObj} {hb : B.M.StableOverAlgebraics} {x y z : B.X → ℂ} {b : ℂ} {m n : ℕ}
    (hd : sdim (whole B.X) ≤ 1) (hx : Scalar hb x) (hy : Scalar hb y) (hz : Scalar hb z)
    (hx' : ∀ p, x p ≠ 0) (hy' : ∀ p, y p ≠ 0) (hz' : ∀ p, z p ≠ b) (hcm : b ∈ Andre.singular)
    (hm : 0 < m) (hn : 0 < n) (U : Ultrafilter (MarkedMatch x y z m n)) :
    ¬ Rapid (U : Filter (MarkedMatch x y z m n)) logSize (fun i => i.distance b 1) := by
  intro hr
  obtain ⟨τ, ht⟩ := fixed_algebraic U σ (singular_alg hcm)
  obtain ⟨u, hu, hu₀, hu'⟩ := rational_cusp
  obtain ⟨e, _, hsep⟩ := cm_contact_separation_at (m := m) hu.analytic hu₀ hu' (singular_image hcm τ) hn
  let cb : Coeff := ⟨b, mem_algebraicClosure_iff.mpr (singular_alg hcm)⟩
  have hs : Scalar hb (fun p => z p - b) := hz.sub (hz.constant cb)
  have hq (f : MarkedMatch x y z m n → ℂ) (hf : ∀ i, ‖f i‖ ≤ i.distance b 1) :
      Rapid (U : Filter (MarkedMatch x y z m n)) logSize (fun i => ‖f i‖) :=
    hr.mono (.of_forall fun _ => norm_nonneg _) (.of_forall hf)
  have hS := hq (fun i => i.σ (z i.p - b)) (fun i => by
    dsimp only
    rw [map_sub]
    exact (le_max_left ..).trans (le_max_right ..))
  have hX := (hq (fun i => i.X⁻¹) (fun i => (le_max_left ..).trans (le_max_left ..))).limit
  have hY := (hq (fun i => i.Y⁻¹) (fun i => (le_max_right ..).trans (le_max_left ..))).limit
  have hR := (hq (fun i => i.Y^n/i.X^m - 1) (fun i => by
    rw [distance, map_one]
    exact (le_max_right ..).trans (le_max_right ..))).limit
  obtain ⟨A, D, hA, hD, hAD, δ, hδ, he⟩ := cuspTerm_limit U p σ hx hy hs hx' hy'
    (fun p => sub_ne_zero.mpr (hz' p)) hd hS (tendsto_zero_iff_norm_tendsto_zero.mpr hX)
    (tendsto_zero_iff_norm_tendsto_zero.mpr hY) (tendsto_zero_iff_norm_tendsto_zero.mpr hR) hu hu₀ e
  obtain ⟨C, _, hh⟩ := hsep hA hD hAD
  obtain ⟨i, hi, hi', hv, he'⟩ := (ht.and ((hr.near C Gap.exponent).and
    ((hδ.near C Gap.exponent).and he))).exists
  let L := Real.exp (C*i.logSize^Gap.exponent)
  have hl : 0 < L := Real.exp_pos _
  dsimp only at he'
  rw [map_sub, hi] at he'
  simp only [distance, map_one, hi, max_le_iff] at hi'
  have hdist := he'.trans (mul_le_mul_of_nonneg_right hv (le_max_of_le_left (norm_nonneg _)))
  have hcontr := hh ((map_ne_zero i.σ).mpr (hx' i.p)) ((map_ne_zero i.σ).mpr (hy' i.p))
    i.hM i.hN (i.h₁.map i.hM i.σ) (i.h₂.map i.hN i.σ)
    (fun h => i.hex (by simpa using h.map (mul_pos hm hn) i.σ.symm))
    hi'.1.1 hi'.1.2 hi'.2.1 hi'.2.2 hdist
  change 1 ≤ L * (2*L)⁻¹ at hcontr
  rw [←div_eq_mul_inv, le_div_iff₀ (by positivity)] at hcontr
  linarith only [hcontr, hl]

end MarkedMatch

open IncidenceCount

/-- A uniform parameter bound for simultaneous ordinary matches near a CM center. -/
theorem cmParameterBound :
  ∀ {B : ModelObj} {hb : B.M.StableOverAlgebraics} {x y z : B.X → ℂ} {b Λ : ℂ}
    {m n : ℕ} {X Y Z R : Fiber}, sdim (whole B.X) ≤ 1 → Scalar hb x → Scalar hb y → Scalar hb z →
    (∀ p, x p ≠ 0) → (∀ p, y p ≠ 0) → (∀ p, z p ≠ b) → b ∈ Andre.singular →
    IsAlgebraic ℚ Λ → Λ ≠ 0 → (Λ = 1 ∨ ∀ k : ℕ, 0 < k → Λ^k ≠ 1) → 0 < m → 0 < n →
    (∀ i, X.a i = 0) → (∀ i, Y.a i = 0) → (∀ i, Z.a i = b) → (∀ i, R.a i = Λ) →
    ∃ (C : ℝ) (k : ℕ), 1 ≤ C ∧ ∀ (p : B.X) {t : ℂ} {M N : ℕ}, 0 < M → 0 < N →
      Correspondence M (z p) (x p) → Correspondence N (z p) (y p) → ¬Correspondence (m*n) (x p) (y p) →
      X.On t (x p)⁻¹ → Y.On t (y p)⁻¹ → Z.On t (z p) → R.On t ((y p)^n/(x p)^m) →
      ∀ σ : ℂ ≃+* ℂ, ‖σ t‖ ≤ Real.exp (C * (1 + Real.log (↑(max M N) : ℝ))^k) := by
  intro B hb x y z b Λ m n X Y Z R hd hx hy hz hx' hy' hz' hc hΛ hnz hi hm hn hX hY hZ hR
  have hg (U : Ultrafilter (MarkedMatch x y z m n)) :
      ¬ Rapid (U : Filter (MarkedMatch x y z m n)) MarkedMatch.logSize (fun i => i.distance b Λ) := by
    rcases hi with rfl | hi
    · exact MarkedMatch.unity hd hx hy hz hx' hy' hz' hc hm hn U
    exact MarkedMatch.nonunity U hc hΛ hnz hi hx' hy'
  obtain ⟨C, k, hC, hgap⟩ := uniform_gap MarkedMatch.one_le (fun i => i.pos hx') hg
  obtain ⟨A, hA, ha⟩ := fiber_exp isAlgebraic_zero X hX
  obtain ⟨D, _, he⟩ := fiber_exp isAlgebraic_zero Y hY
  obtain ⟨E, _, hf⟩ := fiber_exp (singular_alg hc) Z hZ
  obtain ⟨F, _, hr⟩ := fiber_exp hΛ R hR
  let W := max (max A D) (max E F)
  have hw : 1 ≤ W := hA.trans ((le_max_left ..).trans (le_max_left ..))
  refine ⟨W*C, k, one_le_mul_of_one_le_of_one_le hw hC, ?_⟩
  intro p t M N hM hN ex ey exc xt yt zt rt σ
  let i : MarkedMatch x y z m n := ⟨p, σ, M, N, hM, hN, ex, ey, exc⟩
  let L := C * i.logSize^k
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ i.one_le)
  have hle {T : ℝ} (ht : T ≤ W) : Real.exp (T * L) ≤ Real.exp (W * L) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht (zero_le_one.trans hL))
  rw [mul_assoc]
  change ‖σ t‖ ≤ Real.exp (W * L)
  have h' : 1 ≤ Real.exp L * i.distance b Λ := hgap i
  simp only [MarkedMatch.distance, mul_max_of_nonneg _ _ (Real.exp_nonneg _), le_max_iff] at h'
  rcases h' with (h' | h') | (h' | h')
  · exact (ha σ hL xt (by simpa using h')).trans (hle ((le_max_left ..).trans (le_max_left ..)))
  · exact (he σ hL yt (by simpa using h')).trans (hle ((le_max_right ..).trans (le_max_left ..)))
  · exact (hf σ hL zt (by simpa using h')).trans (hle ((le_max_left ..).trans (le_max_right ..)))
  exact (hr σ hL rt (by simpa using h')).trans (hle ((le_max_right ..).trans (le_max_right ..)))

end
end ZilberPink.Legendre.CM.TwoPoles

/-!
## Two poles and a limiting singular modulus

For curves in the Legendre cube, two j-invariants may diverge
together while the third tends to a singular modulus. On an
arithmetic curve an algebraic relation supplies a power ratio after
passing to an ultrafilter. If the limit is a root of unity, taking
a common power reduces it to one.
-/

namespace ZilberPink.Legendre.CM.PoleLimits

open Filter Topology
noncomputable section

theorem Related.balance_normalized {I : Type} {U : Ultrafilter I} {f g : I → ℂ} (h : Related U f g)
    (hf : Tendsto (fun i => ‖f i‖) U atTop) (hg : Tendsto (fun i => ‖g i‖) U atTop) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ ∃ R : ℂ, R ≠ 0 ∧ IsAlgebraic ℚ R ∧
      (R = 1 ∨ ∀ k : ℕ, 0 < k → R^k ≠ 1) ∧ Tendsto (fun i => g i^n / f i^m) U (𝓝 R) := by
  obtain ⟨m, n, hm, hn, R, hR, ha, ht⟩ := h.balance_powers hf hg
  by_cases hu : ∃ k : ℕ, 0 < k ∧ R^k = 1
  · obtain ⟨k, hk, he⟩ := hu
    refine ⟨m*k, n*k, mul_pos hm hk, mul_pos hn hk, 1, one_ne_zero, isAlgebraic_one, .inl rfl, ?_⟩
    simpa only [he, div_pow, pow_mul] using ht.pow k
  push Not at hu
  exact ⟨m, n, hm, hn, R, hR, ha, .inr hu, ht⟩

end
end ZilberPink.Legendre.CM.PoleLimits

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Factors DisjointCusp TriangleCusp AffineLine ModelObj IncidenceCount Filter
open ConjugateCount CM.PoleLimits CM.Node.HeckeTarget
open scoped Topology
open private OpenCurve eventually_open extend_parameter from ZilberPink.BoundaryMatch.Finiteness
open private open_at_both finite_of_two_indices from ZilberPink.BoundaryMatch.SharedPole
open private algebraic_of_scaled from ZilberPink.BoundaryMatch.Matches
noncomputable section

section
variable {k : ℕ} {Y : Subvariety (power k).X} {i j u : Fin k}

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

end

/-- One simultaneous pole with a CM limit for the third invariant
suffices. The input curve can be defined over ℂ. -/
theorem finite_triple_of_two_poles_cm
    {Y : Subvariety (power 3).X} {i j u : Fin 3} (hd : sdim Y ≤ 1) (hij : i ≠ j)
    {l : Filter (power 3).X} [l.NeBot] (hY : ∀ᶠ p in l, p ∈ (Y : Set (power 3).X))
    {b : ℂ} (hi : Tendsto (fun p => ‖invariant p i‖) l atTop)
    (hj : Tendsto (fun p => ‖invariant p j‖) l atTop)
    (hu : Tendsto (fun p => invariant p u) l (𝓝 b)) (hb : b ∈ Andre.singular) :
    (optima (TriangleCusp.joint 3).V.data.e (inside (Y : Set (power 3).X))).Finite := by
  by_cases ha : Chow.DefinedOverAlgebraics (power 3).M.chow (Y : Set (power 3).X)
  swap
  · exact cube_finite_nonarithmetic Y ha
  apply finite_triple_of_ordinary hd
  intro _ hr hmove
  obtain ⟨T, ht, hi', hj', hu'⟩ := open_at_contact hd (hmove u) (singular_alg hb) ha hY hi hj
  letI := ht
  let U := Ultrafilter.of (comap T.val l)
  have hU : Tendsto T.val (U : Filter T.obj.X) l := tendsto_comap.mono_left (Ultrafilter.of_le _)
  have hd' := T.dimension.le.trans hd
  let f (r : Fin 3) (p : T.obj.X) := invariant (T.val p) r
  have hf (r : Fin 3) : Scalar T.stable (f r) := by
    have h : Scalar (DisjointCusp.stable 3) (fun x => invariant x r) :=
      ⟨regular_jMap.comp (origin.slot_regular line 3 r), fun σ x => invariant_act σ x r⟩
    exact h.restrict T
  have hrel : Related U (f i) (f j) := by
    obtain ⟨P, hP, he⟩ := (hf i).relation (hf j) hd'
    exact ⟨P, hP, .of_forall he⟩
  obtain ⟨m, n, hm, hn, Λ, hnz, hΛ, he, hlim⟩ := hrel.balance_normalized (hi.comp hU) (hj.comp hU)
  have hv : Scalar T.stable (fun p => f j p ^ n / f i p ^ m) := by
    simpa only [div_eq_mul_inv] using ((hf j).pow n).mul (((hf i).pow m).inv (fun p => pow_ne_zero _ (hi' p)))
  have hinv {r : Fin 3} (h : Tendsto (fun p => ‖invariant p r‖) l atTop) :
      Tendsto (fun p => (f r p)⁻¹) (U : Filter T.obj.X) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [f, norm_inv, Function.comp_def] using tendsto_inv_atTop_zero.comp (h.comp hU)
  let a : Coeff := ⟨b, mem_algebraicClosure_iff.mpr (singular_alg hb)⟩
  let c : Coeff := ⟨Λ, mem_algebraicClosure_iff.mpr hΛ⟩
  obtain ⟨s, X, W, Z, R, hs, hX, hW, hZ, hR, hs'⟩ :=
    CM.PoleLimits.exists_parameter hd' ((hf i).inv hi') ((hf j).inv hj') (hf u) hv
      (fun p => inv_ne_zero (hi' p)) (a := 0) (b := a) (c := c) U (hinv hi) (hinv hj) (hu.comp hU) hlim
  obtain ⟨C, k, hC, hbound⟩ :=
    CM.TwoPoles.cmParameterBound hd' (hf i) (hf j) (hf u) hi' hj' hu' hb hΛ hnz he hm hn hX hW hZ hR
  obtain ⟨D, hD, hden⟩ := X.denominator_aux Z hX (fun v => (hZ v).symm ▸ singular_integral hb)
  obtain ⟨P, hP, hp⟩ := X.auxiliary_relation hX
  obtain ⟨t, hfin, hext⟩ := extend_parameter T hd s hs
  let E := {p ∈ (Y : Set (power 3).X) | t p = 0 ∨ CM.Correspondence (m*n) (invariant p i) (invariant p j)}
  have hE : E.Finite := by
    apply ((hfin 0).union (bounded_matches hd hij hr (m*n))).subset
    rintro p ⟨hy, h | h⟩
    · exact .inl ⟨hy, h⟩
    exact .inr ⟨hy, m*n, mul_pos hm hn, le_rfl, h⟩
  let S := ordinaryTriples Y \ E
  have hS : S ⊆ DisjointCusp.below (TriangleCusp.joint 3).V Y :=
    fun _ h => ordinaryTriples_subset hd hr h.1
  have lift (p) (h : p ∈ S) : ∃ q : T.obj.X, T.val q = p ∧ t p = s q :=
    (hext p h.1.1).resolve_left (fun e => h.2 ⟨h.1.1, .inl e⟩)
  have hc (p) (h : p ∈ S) : IsIntegral ℤ ((D : ℂ) * t p) := by
    obtain ⟨q, rfl, eq⟩ := lift p h
    rw [eq]
    exact hden (hi' q) (hs' q).1 (hs' q).2.2.1 (h.1.2.2 i u)
  have hpoly (p) (h : p ∈ S) : MvPolynomial.eval ![invariant p i, t p] P = 0 := by
    obtain ⟨q, rfl, eq⟩ := lift p h
    rw [eq]
    exact hp (hi' q) (fun e => h.2 ⟨h.1.1, .inl (eq.trans e)⟩) (hs' q).1
  have hD' : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hD)
  have hSF : S.Finite := by
    apply finite_of_two_indices hd (hmove i) hS t
      (fun w => (hfin w).subset (fun _ h => ⟨h.1.1.1, h.2⟩)) hP hpoly
      (fun _ h => h.1.2.2 u i) (fun _ h => h.1.2.2 u j)
      (fun p h => ⟨algebraic_invariant_below hd ha (hS h) i, algebraic_invariant_below hd ha (hS h) u,
        algebraic_of_scaled hD (hc p h)⟩) (show 0 ≤ Real.log (D : ℝ) + C by linarith) k
    intro p h M N hM hN e₁ e₂ K _ w hw
    obtain ⟨q, rfl, eq⟩ := lift p h
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hs' q
    have hex : ¬CM.Correspondence (m*n) (f i q) (f j q) := fun e => h.2 ⟨h.1.1, .inr e⟩
    have hσ := hbound q hM hN e₁ e₂ hex h₁ h₂ h₃ h₄
    have hℤ := hc _ h
    rw [←eq, ←hw] at hσ
    rw [←hw] at hℤ
    have hL : 1 ≤ (1 + Real.log ((max M N : ℕ) : ℝ))^k := one_le_pow₀
      (le_add_of_nonneg_right (Real.log_nonneg (Nat.one_le_cast.mpr (hM.trans_le (le_max_left ..)))))
    exact (height_of_orbit K w hD hℤ (mul_nonneg (zero_le_one.trans hC) (zero_le_one.trans hL)) hσ).trans
      (by rw [add_mul]; exact add_le_add_left (le_mul_of_one_le_right hD' hL) _)
  exact (hE.union hSF).subset (fun p hp => (em (p ∈ E)).imp_right (fun h => ⟨hp, h⟩))

end
end ZilberPink.Legendre.ModularValuation

/-! ## Full modular tuples

A full tuple avoids all CM slots and all pairwise Hecke correspondences.
On an irreducible subvariety, properness of each of these countably many
closed loci suffices to avoid them simultaneously.
-/

namespace ZilberPink.Legendre.HeckeExcess.Orbit
open Set Coordinates DisjointCusp TriangleCusp AffineLine Factors IsogenyHeight
open ModularValuation (tupleJ closed_constant closed_correspondence)
open private slot cm_slot from ZilberPink.ModularIndices.Generic
noncomputable section
variable {k : ℕ}

theorem jClasses_full_iff (x : (target k).X) :
    (jClasses x).ncard = k ↔ (∀ i, tupleJ x i ∉ Andre.singular) ∧
      ∀ i j, i ≠ j → ∀ n, 0 < n → ¬ CM.Correspondence n (tupleJ x i) (tupleJ x j) := by
  obtain ⟨y, rfl⟩ := invariants_surjective k x
  have he : (parameterClasses (parameters y)).ncard = k ↔ Free (parameters y) :=
    ⟨fun h => HeckeSurface.free_of_rank (h.trans (Nat.card_fin k).symm),
      fun h => h.rank.trans (Nat.card_fin k)⟩
  have hc (i) : parameters y i ∈ exceptional ↔ jInvariant (parameters y i) ∈ Andre.singular := by
    rw [cm_slot]
    exact ⟨fun ⟨z, h, hq, hj⟩ => ⟨z, ⟨h, hq⟩, hj.symm⟩, fun ⟨z, ⟨h, hq⟩, hj⟩ => ⟨z, h, hq, hj.symm⟩⟩
  have hm (i j) := periodMatch_iff_correspondence (x:=parameters y i) (y:=parameters y j)
    (coord_notMem _) (coord_notMem _)
  simp only [jClasses_invariants, he, Free, slot, hc, hm, not_exists, not_and]

/-- Neither a CM value nor a correspondence of fixed positive determinant
between distinct slots may hold throughout the subvariety. -/
theorem exists_full_tuple_iff (C : Subvariety (target k).X) :
    (∃ y ∈ (C : Set (target k).X), (jClasses y).ncard = k) ↔
      (∀ i b, b ∈ Andre.singular → ¬ ∀ y ∈ (C : Set (target k).X), tupleJ y i = b) ∧
      (∀ i j, i ≠ j → ∀ n, 0 < n → ¬ ∀ y ∈ (C : Set (target k).X),
        CM.Correspondence n (tupleJ y i) (tupleJ y j)) := by
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨hc, hm⟩ := (jClasses_full_iff y).mp h
    exact ⟨fun i b hb he => hc i ((he y hy).symm ▸ hb), fun i j hij n hn he => hm i j hij n hn (he y hy)⟩
  rintro ⟨hc, hm⟩
  have hs : Andre.singular.Countable := by rw [Andre.singular_eq]; exact countable_exceptional.image _
  letI := hs.to_subtype
  letI := (target k).M.locallyCompactSpace_points
  let A (v : Fin k × Andre.singular) := {y : (target k).X | tupleJ y v.1 = v.2.val}
  let B (v : {p : Fin k × Fin k // p.1 ≠ p.2} × {n : ℕ // 0 < n}) :=
    {y : (target k).X | CM.Correspondence v.2.val (tupleJ y v.1.val.1) (tupleJ y v.1.val.2)}
  obtain ⟨y, hy, hn⟩ := (target k).M.exists_avoiding_countable C ((countable_range A).union (countable_range B)) (by
    rintro _ (⟨⟨i, b⟩, rfl⟩|⟨⟨p, n⟩, rfl⟩)
    · exact ⟨closed_constant _ _, hc _ _ b.property⟩
    exact ⟨closed_correspondence _ _ _ n.property, hm _ _ p.property _ n.property⟩)
  refine ⟨y, hy, (jClasses_full_iff y).mpr ⟨fun i hi => ?_, fun i j hij n hp h => ?_⟩⟩
  · exact hn ⟨_, .inl ⟨(i, ⟨_, hi⟩), rfl⟩, rfl⟩
  exact hn ⟨_, .inr ⟨(⟨(i, j), hij⟩, ⟨n, hp⟩), rfl⟩, h⟩

end
end ZilberPink.Legendre.HeckeExcess.Orbit

/-!
## Two poles in affine modular coordinates

The pole condition belongs to the curve in j-space. Every
dominant Legendre lift misses at most finitely many points,
so it sees the same limiting data.
-/

namespace ZilberPink.Legendre.ModularValuation

open Set Filter Topology Coordinates TriangleCusp DisjointCusp Factors
open HeckeExcess.Orbit (jClasses)
open private HeckeExcess.Orbit.nondense_classes from ZilberPink.ModularIndices.Generic
noncomputable section

def CMDoublePole (C : Subvariety (target 3).X) : Prop :=
  ∃ (i j u : Fin 3) (l : Filter (target 3).X) (b : ℂ), i ≠ j ∧ l.NeBot ∧
    (∀ᶠ p in l, p ∈ (C : Set (target 3).X)) ∧
    Tendsto (fun p => ‖tupleJ p i‖) l atTop ∧ Tendsto (fun p => ‖tupleJ p j‖) l atTop ∧
    Tendsto (fun p => tupleJ p u) l (𝓝 b) ∧ b ∈ Andre.singular

variable {C : Subvariety (target 3).X}

/-- Includes lifts of points and curves, with no independence condition. -/
theorem CMDoublePole.finite_over (h : CMDoublePole C)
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
  obtain ⟨i, j, u, l, b, hij, hl, hc, hi, hj, hu, hb⟩ := h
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
  have ht {r : Fin 3} (h : Tendsto (fun x => ‖tupleJ x r‖) l atTop) :
      Tendsto (fun x => ‖invariant x r‖) (map f l) atTop :=
    tendsto_map'_iff.mpr (h.congr' (hf.mono fun x hx => congrArg norm (congrFun hx.2.symm r)))
  exact finite_triple_of_two_poles_cm (by omega) hij (eventually_map.mpr (hf.mono fun _ h => h.1))
    (ht hi) (ht hj) (tendsto_map'_iff.mpr (hu.congr' (hf.mono fun x hx => congrFun hx.2.symm u))) hb

/-- With a full tuple somewhere on the curve, only finitely many
points have at most one non-CM isogeny class. -/
theorem CMDoublePole.finite_classes (h : CMDoublePole C)
    (hd : sdim C ≤ 1) (hg : ∃ y ∈ (C : Set (target 3).X), (jClasses y).ncard = 3) :
    {y ∈ (C : Set (target 3).X) | (jClasses y).ncard ≤ 1}.Finite := by
  have hn := HeckeExcess.Orbit.nondense_classes C hg fun Y he =>
    Variation.boundsDrops_of_finite (h.finite_over hd (image_subset_iff.mp (he ▸ subset_closure)))
  apply ((target 3).M.finite_proper_curve hd isClosed_closure hn.le hn.not_ge).subset
  rintro y ⟨hy, hr⟩
  exact subset_closure ⟨hy, by omega⟩

/-- The source may have arbitrary dimension and the invariant map
need not be dominant. -/
theorem CMDoublePole.modular (h : CMDoublePole C)
    (hd : sdim C ≤ 1) {S : ModelObj} {r : ℕ} {V : Variation S.M r} (U : Fin 3 → UpperCharts S.M)
    (hr : ∀ x, V.pointOrbitRank x = (classes (fun i => (U i).value x x)).ncard)
    (hc : ∀ x, jValues U x ∈ (C : Set (target 3).X)) : Variation.PullbackZilberPink (A:=S) V :=
  V.pullbackZilberPink_iff.mpr (fun _ hA => finite_modular_input U hr hA (fun x _ => hc x)
    (fun x _ => (V.domain_isGreatest (whole S.X)).2 ⟨x, mem_univ _, rfl⟩)
    (fun _ hy _ => h.finite_over hd hy))

end
end ZilberPink.Legendre.ModularValuation
