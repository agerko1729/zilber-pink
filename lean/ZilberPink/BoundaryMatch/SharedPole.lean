import ZilberPink.BoundaryMatch.CuspGap
import ZilberPink.BoundaryMatch.Finiteness

/-!
# The parameter height at simultaneous Hecke matches

Away from the fixed correspondence, at least one of the four differences
from the boundary values is large at each embedding. Its fiber equation
bounds the parameter there. The choice can depend on the embedding.
-/

namespace ZilberPink.Legendre.CM.TwoPoles

open Set PoleLimits IncidenceCount Ordinary
noncomputable section

private theorem cost_le {A B : ℝ} (h : A ≤ B) (N : ℕ) : cost A N ≤ cost B N :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (by positivity))

private theorem fiber_bound {b : ℂ} (hb : IsAlgebraic ℚ b) (F : Fiber)
    (hF : ∀ i, F.a i = b) {C : ℝ} (hC : 1 ≤ C) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (σ : ℂ ≃+* ℂ) {t x : ℂ} {N : ℕ}, 0 < N → F.On t x →
      1 ≤ cost C N * ‖σ (x-b)‖ → ‖σ t‖ ≤ cost A N := by
  obtain ⟨U, hU, hu⟩ := F.away (fun i => (hF i).symm ▸ hb)
  refine ⟨U + F.m * C, hU.trans (le_add_of_nonneg_right (by positivity)), ?_⟩
  intro σ t x N hN he hd
  let L := (1 + Real.log (N : ℝ)) ^ 72
  have hL : 1 ≤ L :=
    one_le_pow₀ (le_add_of_nonneg_right (Real.log_nonneg (Nat.one_le_cast.mpr hN)))
  have ht : 1 ≤ cost C N := Real.one_le_exp (mul_nonneg (zero_le_one.trans hC) (zero_le_one.trans hL))
  refine (le_max_left _ 1).trans ((hu σ he ht (fun i => by rw [hF i]; exact hd)).trans ?_)
  change U * Real.exp (C * L) ^ F.m ≤ Real.exp ((U + F.m * C) * L)
  rw [add_mul, mul_assoc, Real.exp_add, Real.exp_nat_mul]
  refine mul_le_mul_of_nonneg_right ((le_mul_of_one_le_right (by positivity) hL).trans ?_) (by positivity)
  linarith only [Real.add_one_le_exp (U * L)]

theorem orbit_bound {b : ℂ} (hb : IsAlgebraic ℚ b) (ho : b ∉ Andre.singular)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {X Y Z R : Fiber}
    (hX : ∀ i, X.a i = 0) (hY : ∀ i, Y.a i = 0) (hZ : ∀ i, Z.a i = b) (hR : ∀ i, R.a i = 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {t x y z : ℂ} {M N : ℕ}, x ≠ 0 → y ≠ 0 → 0 < M → 0 < N →
      Correspondence M z x → Correspondence N z y → ¬Correspondence (m*n) x y →
      X.On t x⁻¹ → Y.On t y⁻¹ → Z.On t z → R.On t (y^n/x^m) →
      ∀ σ : ℂ ≃+* ℂ, ‖σ t‖ ≤ cost C (max M N) := by
  let S := range (fun σ : ℂ ≃+* ℂ => σ b)
  have : Finite S := (finite_conjugates hb).to_subtype
  have ha (p : S) : IsAlgebraic ℚ p.val := by
    obtain ⟨σ, he⟩ := p.property
    rw [←he]
    exact hb.algHom σ.toRingHom.toRatAlgHom
  have hs (p : S) : p.val ∉ Andre.singular := by
    obtain ⟨σ, he⟩ := p.property
    rw [←he]
    exact fun h => ho (by simpa using PoleLimits.stable h σ.symm)
  choose A hA hgap using fun p : S => separation (ha p) (hs p) hm hn
  obtain ⟨B, hB⟩ := Finite.exists_le A
  have hB' : 1 ≤ B := (hA ⟨b, RingEquiv.refl ℂ, rfl⟩).trans (hB _)
  obtain ⟨Cx, hx, fx⟩ := fiber_bound isAlgebraic_zero X hX hB'
  obtain ⟨Cy, _, fy⟩ := fiber_bound isAlgebraic_zero Y hY hB'
  obtain ⟨Cz, _, fz⟩ := fiber_bound hb Z hZ hB'
  obtain ⟨Cr, _, fr⟩ := fiber_bound isAlgebraic_one R hR hB'
  refine ⟨max (max Cx Cy) (max Cz Cr), hx.trans ((le_max_left ..).trans (le_max_left ..)), ?_⟩
  intro t x y z M N h₁ h₂ hM hN ex ey exc xt yt zt rt σ
  let p : S := ⟨σ b, σ, rfl⟩
  have hg := hgap p ((map_ne_zero σ).mpr h₁) ((map_ne_zero σ).mpr h₂) hM hN
    (ex.map hM σ) (ey.map hN σ) (fun h => exc (by simpa using h.map (mul_pos hm hn) σ.symm))
  have hg' := hg.trans (mul_le_mul_of_nonneg_right (cost_le (hB p) _) (by positivity))
  have hl : 0 < max M N := hM.trans_le (le_max_left ..)
  have hc : 0 ≤ cost B (max M N) := (Real.exp_pos _).le
  simp only [mul_max_of_nonneg _ _ hc, le_max_iff] at hg'
  rcases hg' with (h | h) | (h | h)
  · exact (fx σ hl xt (by simpa using h)).trans (cost_le ((le_max_left ..).trans (le_max_left ..)) _)
  · exact (fy σ hl yt (by simpa using h)).trans (cost_le ((le_max_right ..).trans (le_max_left ..)) _)
  · exact (fz σ hl zt (by simpa [p] using h)).trans (cost_le ((le_max_left ..).trans (le_max_right ..)) _)
  exact (fr σ hl rt (by simpa using h)).trans (cost_le ((le_max_right ..).trans (le_max_right ..)) _)

end
end ZilberPink.Legendre.CM.TwoPoles

/-!
# Shared poles on a complex modular triple

Both divergent invariants have positive powers whose ratio tends to one.
The third has a finite non-CM limit. There is no condition
on other branches, on the degrees of the projections or on the genus.
-/

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Factors DisjointCusp TriangleCusp AffineLine ModelObj IncidenceCount Filter
open CM.PoleLimits CM.Node.HeckeTarget
open scoped Topology
open private OpenCurve eventually_open open_at_pole extend_parameter from ZilberPink.BoundaryMatch.Finiteness
noncomputable section

variable {k : ℕ} {Y : Subvariety (power k).X} {i j u : Fin k}

/-- The limit of the ratio may equivalently be a root of unity, by
raising both powers to its order. A sequence in the curve suffices. -/
def SharedPole (Y : Subvariety (power k).X) (i j u : Fin k) : Prop :=
  ∃ (l : Filter (power k).X) (b : ℂ) (m n : ℕ), l.NeBot ∧
    (∀ᶠ p in l, p ∈ (Y : Set (power k).X)) ∧ 0 < m ∧ 0 < n ∧
    Tendsto (fun p => ‖invariant p i‖) l atTop ∧ Tendsto (fun p => ‖invariant p j‖) l atTop ∧
    Tendsto (fun p => invariant p u) l (𝓝 b) ∧
    Tendsto (fun p => invariant p j ^ n / invariant p i ^ m) l (𝓝 1) ∧
    b ∉ Andre.singular

private theorem open_at_both (hd : sdim Y ≤ 1)
    (ha : Chow.DefinedOverAlgebraics (power k).M.chow (Y : Set (power k).X))
    {l : Filter (power k).X} [l.NeBot] (hY : ∀ᶠ p in l, p ∈ (Y : Set (power k).X))
    (hi : Tendsto (fun p => ‖invariant p i‖) l atTop)
    (hj : Tendsto (fun p => ‖invariant p j‖) l atTop) :
    ∃ T : OpenCurve Y, (comap T.val l).NeBot ∧
      (∀ p, invariant (T.val p) i ≠ 0) ∧ (∀ p, invariant (T.val p) j ≠ 0) := by
  obtain ⟨S, _, hi'⟩ := open_at_pole hd ha hY hi
  obtain ⟨U, _, hj'⟩ := open_at_pole hd ha hY hj
  have h : ∀ᶠ p in l, p ∈ (S.U ∩ U.U) ∩ (Y : Set (power k).X) := by
    filter_upwards [eventually_open S hd hY hi, eventually_open U hd hY hj] with p hs hu
    exact ⟨⟨hs.1, hu.1⟩, hs.2⟩
  let T : OpenCurve Y := ⟨S.U ∩ U.U, S.isOpen.inter U.isOpen, h.exists, by
    rintro σ p ⟨⟨hs, hu⟩, hy⟩
    obtain ⟨a, b⟩ := S.invariant σ ⟨hs, hy⟩
    exact ⟨⟨a, (U.invariant σ ⟨hu, hy⟩).1⟩, b⟩, fun _ hp => S.good ⟨hp.1.1, hp.2⟩⟩
  refine ⟨T, comap_neBot_iff_frequently.mpr ?_, fun p => ?_, fun p => ?_⟩
  · exact h.frequently.mono fun p hp => ⟨⟨p, hp⟩, rfl⟩
  · exact hi' ⟨p.val, p.property.1.1, p.property.2⟩
  exact hj' ⟨p.val, p.property.1.2, p.property.2⟩

private theorem SharedPole.parameter (h : SharedPole Y i j u) (hd : sdim Y ≤ 1)
    (ha : Chow.DefinedOverAlgebraics (power k).M.chow (Y : Set (power k).X)) :
    ∃ (b : ℂ) (m n : ℕ) (t : (power k).X → ℂ) (X W Z R : Fiber),
      IsAlgebraic ℚ b ∧ b ∉ Andre.singular ∧ 0 < m ∧ 0 < n ∧
      (∀ w, {p ∈ (Y : Set (power k).X) | t p = w}.Finite) ∧
      (∀ a, X.a a = 0) ∧ (∀ a, W.a a = 0) ∧ (∀ a, Z.a a = b) ∧ (∀ a, R.a a = 1) ∧
      ∀ p ∈ (Y : Set (power k).X), X.On (t p) (invariant p i)⁻¹ ∧ W.On (t p) (invariant p j)⁻¹ ∧
        Z.On (t p) (invariant p u) ∧ R.On (t p) (invariant p j ^ n / invariant p i ^ m) := by
  obtain ⟨l, b, m, n, hl, hy, hm, hn, hi, hj, hu, hr, ho⟩ := h
  letI := hl
  obtain ⟨T, hl', hi', hj'⟩ := open_at_both hd ha hy hi hj
  let l' := comap T.val l
  have : l'.NeBot := hl'
  have ht : Tendsto T.val l' l := tendsto_comap
  let f (r : Fin k) (x : T.obj.X) := invariant (T.val x) r
  have hf (r : Fin k) : Scalar T.stable (f r) := by
    have h : Scalar (DisjointCusp.stable k) (fun x => invariant x r) :=
      ⟨regular_jMap.comp (origin.slot_regular line k r), fun σ x => invariant_act σ x r⟩
    exact h.restrict T
  have hs := (hf i).inv hi'
  have hratio : Scalar T.stable (fun p => f j p ^ n / f i p ^ m) := by
    let P : MvPolynomial (Fin 2) Coeff := MvPolynomial.X 0 ^ n * MvPolynomial.X 1 ^ m
    have he : (fun p => f j p ^ n / f i p ^ m) =
        (fun p => MvPolynomial.aeval ![f j p, (f i p)⁻¹] P) := by
      funext p
      simp [P, div_eq_mul_inv]
    rw [he]
    exact (hf j).pair hs P
  have hinv (r : Fin k) (h : Tendsto (fun p => ‖invariant p r‖) l atTop) :
      Tendsto (fun p => (f r p)⁻¹) l' (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [f, norm_inv, Function.comp_def] using tendsto_inv_atTop_zero.comp (h.comp ht)
  have hb := hs.limit_alg (hf u) (T.dimension.le.trans hd)
    (fun p => inv_ne_zero (hi' p)) (hinv i hi) (hu.comp ht)
  let b' : Coeff := ⟨b, mem_algebraicClosure_iff.mpr hb⟩
  obtain ⟨s, X, W, Z, R, hs', hX, hW, hZ, hR, he⟩ :=
    CM.PoleLimits.exists_parameter (T.dimension.le.trans hd) hs ((hf j).inv hj') (hf u) hratio
      (fun p => inv_ne_zero (hi' p)) (a := 0) (b := b') (c := 1) l'
      (hinv i hi) (hinv j hj) (hu.comp ht) (hr.comp ht)
  obtain ⟨t, ht', he'⟩ := extend_parameter T hd s hs'
  refine ⟨b, m, n, t, X, W, Z, R, hb, ho, hm, hn, ht', hX, hW, hZ, hR, fun p hp => ?_⟩
  rcases he' p hp with e | ⟨q, rfl, e⟩
  · simp only [e, Fiber.On, ne_eq, not_true_eq_false, false_implies, and_self]
  rw [e]
  exact he q

end
end ZilberPink.Legendre.ModularValuation

/-!
## Two degrees and a single height

A bound for the maximum of two degrees does not give a bound for an
arbitrarily chosen degree. Split by which pair has the larger minimum.
Each half then satisfies the one-pair estimate for every degree of that pair.
-/

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Factors DisjointCusp TriangleCusp ModelObj IncidenceCount
open Precision.LineApprox CM.PoleLimits
noncomputable section
variable {k : ℕ} {Y : Subvariety (power k).X} {i j u : Fin k}

private theorem finite_of_two_indices (hd : sdim Y ≤ 1) (hi : ¬ConstantSlot Y i)
    {S : Set (power k).X} (hS : S ⊆ DisjointCusp.below (TriangleCusp.joint k).V Y)
    (t : (power k).X → ℂ) (hf : ∀ w, {x ∈ S | t x = w}.Finite)
    {P : PrimeChart.Pol 2} (hp : P ≠ 0) (hr : ∀ x ∈ S, MvPolynomial.eval ![invariant x i, t x] P = 0)
    (h₁ : ∀ x ∈ S, relatedJ (invariant x u) (invariant x i))
    (h₂ : ∀ x ∈ S, relatedJ (invariant x u) (invariant x j))
    (ha : ∀ x ∈ S, IsAlgebraic ℚ (invariant x i) ∧ IsAlgebraic ℚ (invariant x u) ∧ IsAlgebraic ℚ (t x))
    {C : ℝ} (hC : 0 ≤ C) (e : ℕ)
    (ht : ∀ x ∈ S, ∀ {M N : ℕ}, 0 < M → 0 < N →
      CM.Correspondence M (invariant x u) (invariant x i) → CM.Correspondence N (invariant x u) (invariant x j) →
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (w : K), (w:ℂ) = t x →
        absoluteHeight w ≤ C * (1 + Real.log ((max M N : ℕ):ℝ))^e) :
    S.Finite := by
  classical
  let d (x : (power k).X) (l : Fin k) (M : ℕ) :=
    0 < M ∧ CM.Correspondence M (invariant x u) (invariant x l)
  let R := {x ∈ S | ∀ M, d x i M → ∃ N, d x j N ∧ N ≤ M}
  have half {T : Set (power k).X} (hT : T ⊆ S) {l : Fin k}
      (hl : ∀ x ∈ S, relatedJ (invariant x u) (invariant x l))
      (pair : ∀ x ∈ T, ∀ L, d x l L → ∃ M N, d x i M ∧ d x j N ∧ max M N = L) :
      T.Finite := by
    apply finite_of_auxiliary_height hd hi (hT.trans hS) t
      (fun w => (hf w).subset (fun _ hx => ⟨hT hx.1, hx.2⟩)) hp
      (fun x hx => hr x (hT hx)) (fun x hx => hl x (hT hx)) (fun x hx => ha x (hT hx)) hC e
    intro x hx L hL he K _ w hw
    obtain ⟨M, N, hm, hn, rfl⟩ := pair x hx L ⟨hL, he⟩
    exact ht x (hT hx) hm.1 hn.1 hm.2 hn.2 K w hw
  have hR : R.Finite := by
    apply half (fun _ hx => hx.1) h₁
    intro x hx M hm
    obtain ⟨N, hn, le⟩ := hx.2 M hm
    exact ⟨M, N, hm, hn, max_eq_left le⟩
  have hR' : (S \ R).Finite := by
    apply half (fun _ hx => hx.1) h₂
    intro x hx N hn
    have h : ¬∀ M, d x i M → ∃ N, d x j N ∧ N ≤ M := fun h => hx.2 ⟨hx.1, h⟩
    push Not at h
    obtain ⟨M, hm, hh⟩ := h
    exact ⟨M, N, hm, hn, max_eq_right (hh N hn).le⟩
  exact (hR.union hR').subset (fun x hx => (em (x ∈ R)).imp_right (fun h => ⟨hx, h⟩))

open ConjugateCount AffineLine
open private algebraic_of_scaled from ZilberPink.BoundaryMatch.Matches

/-- One shared pole suffices for all optima in the triple. No arithmetic
assumption is imposed on the input curve. -/
theorem SharedPole.finite_triple {Y : Subvariety (power 3).X} {i j u : Fin 3}
    (h : SharedPole Y i j u) (hd : sdim Y ≤ 1) (hij : i ≠ j) :
    (optima (TriangleCusp.joint 3).V.data.e (inside (Y : Set (power 3).X))).Finite := by
  by_cases ha : Chow.DefinedOverAlgebraics (power 3).M.chow (Y : Set (power 3).X)
  swap
  · exact cube_finite_nonarithmetic Y ha
  apply finite_triple_of_ordinary hd
  intro _ hr hmove
  obtain ⟨b, m, n, t, X, W, Z, R, hb, ho, hm, hn, hf, hX, hW, hZ, hR, he⟩ := h.parameter hd ha
  obtain ⟨P, hP, hp⟩ := X.auxiliary_relation hX
  obtain ⟨D, L, hD, hden⟩ := Fiber.denominator_shared X W Z R hm hn hX hW
    (fun a => (hZ a).symm ▸ hb) (fun a => (hR a).symm ▸ isAlgebraic_one)
    (by intro V a b _; rw [hR b, inv_one]; exact ⟨one_ne_zero, V.one_mem, V.one_mem⟩)
  obtain ⟨C, hC, hbound⟩ := CM.TwoPoles.orbit_bound hb ho hm hn hX hW hZ hR
  let B := max (m*n) L
  let E := {p ∈ (Y : Set (power 3).X) | t p = 0 ∨ invariant p i = 0 ∨ invariant p j = 0 ∨
    ∃ d, 0 < d ∧ d ≤ B ∧ CM.Correspondence d (invariant p i) (invariant p j)}
  have hE : E.Finite := by
    apply ((hf 0).union ((finite_invariant_fiber hd (hmove i) 0).union
      ((finite_invariant_fiber hd (hmove j) 0).union (bounded_matches hd hij hr B)))).subset
    rintro p ⟨hy, ht | hi | hj | he⟩
    · exact .inl ⟨hy, ht⟩
    · exact .inr (.inl ⟨hy, hi⟩)
    · exact .inr (.inr (.inl ⟨hy, hj⟩))
    exact .inr (.inr (.inr ⟨hy, he⟩))
  let S := ordinaryTriples Y \ E
  have hS : S ⊆ DisjointCusp.below (TriangleCusp.joint 3).V Y :=
    fun _ hx => ordinaryTriples_subset hd hr hx.1
  have excl (p) (h : p ∈ S) (d : ℕ) (hd : 0 < d) (hle : d ≤ B) :
      ¬ CM.Correspondence d (invariant p i) (invariant p j) :=
    fun e => h.2 ⟨h.1.1, .inr (.inr (.inr ⟨d, hd, hle, e⟩))⟩
  have hnz (p) (h : p ∈ S) : t p ≠ 0 ∧ invariant p i ≠ 0 ∧ invariant p j ≠ 0 ∧
      ¬ CM.Correspondence (m*n) (invariant p i) (invariant p j) :=
    ⟨fun e => h.2 ⟨h.1.1, .inl e⟩, fun e => h.2 ⟨h.1.1, .inr (.inl e)⟩,
      fun e => h.2 ⟨h.1.1, .inr (.inr (.inl e))⟩, excl p h _ (mul_pos hm hn) (le_max_left ..)⟩
  have hc (p) (h : p ∈ S) : IsIntegral ℤ ((D : ℂ) * t p) := by
    obtain ⟨a, b, c, d⟩ := he p h.1.1
    exact hden (hnz p h).2.1 (hnz p h).2.2.1 a b c d (h.1.2.2 i u) (h.1.2.2 i j)
      (fun k hk e => excl p h k hk (e.trans (le_max_right ..)))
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
    obtain ⟨h₁, h₂, h₃, h₄⟩ := he p h.1.1
    have hb := hbound hi hj hM hN e₁ e₂ hex h₁ h₂ h₃ h₄
    have hd := hc p h
    rw [←hw] at hd hb
    have hL : 1 ≤ (1 + Real.log ((max M N : ℕ) : ℝ))^72 := one_le_pow₀
      (le_add_of_nonneg_right (Real.log_nonneg (Nat.one_le_cast.mpr (hM.trans_le (le_max_left ..)))))
    exact (height_of_orbit K w hD hd (mul_nonneg (zero_le_one.trans hC) (zero_le_one.trans hL)) hb).trans
      (by rw [add_mul]; exact add_le_add_left (le_mul_of_one_le_right hD' hL) _)
  exact (hE.union hfin).subset (fun p hp => (em (p ∈ E)).imp_right (fun h => ⟨hp, h⟩))

end
end ZilberPink.Legendre.ModularValuation
