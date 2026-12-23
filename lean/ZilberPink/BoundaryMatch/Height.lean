import ZilberPink.BoundaryMatch.Conjugate
import ZilberPink.BoundaryMatch.Contact
import ZilberPink.PlaneCurves.TwoMatches
import ZilberPink.HeckeRatio.AtInfinity
import ZilberPink.HeckeRatio.Absorption

/-!
# Height bounds from controlled pairs of limits
-/

/-!
## Dependence at a limiting pair of modular invariants
-/

namespace ZilberPink.Legendre.CM.Disk

def dependent (a b : ℂ) : Prop :=
  a ∈ Andre.singular ∨ b ∈ Andre.singular ∨ IncidenceCount.relatedJ a b

theorem dependent.map {a b : ℂ} (h : dependent a b) (σ : ℂ ≃+* ℂ) : dependent (σ a) (σ b) := by
  rcases h with ha | hb | ⟨n, hn, he⟩
  · exact .inl (PoleLimits.stable ha σ)
  · exact .inr (.inl (PoleLimits.stable hb σ))
  exact .inr (.inr ⟨n, hn, he.map hn σ⟩)

/-- The second match can be controlled at every archimedean embedding.
The second alternative permits two nonisogenous ordinary centers. -/
def LimitPair (a b : ℂ) : Prop :=
  dependent a b ∨ ∀ σ : ℂ ≃+* ℂ, Ordinary.incompatible (σ a) (σ b)

end ZilberPink.Legendre.CM.Disk

/-!
## Separation near limiting pairs of orbit dimension at most one

The two CM case uses an equation of the curve. At ordinary
algebraic centers the nonzero quadratic obstruction instead
has a transcendence measure.
-/

namespace ZilberPink.Legendre.CM.Disk

open Node.HeckeTarget
noncomputable section

theorem polynomial_exp {C : ℝ} (hC : 0 < C) (k : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ, 1 ≤ t → C*t^k ≤ Real.exp (A*(1+Real.log t)) := by
  refine ⟨1+|Real.log C|+k, by positivity, fun t ht => ?_⟩
  have hl := Real.log_nonneg ht
  have h₁ : Real.log C ≤ 1+|Real.log C|+(k:ℝ) := by
    linarith [le_abs_self (Real.log C), Nat.cast_nonneg (α:=ℝ) k]
  have h₂ : (k:ℝ) ≤ 1+|Real.log C|+k := by linarith [abs_nonneg (Real.log C)]
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul hC.ne' (by positivity), Real.log_pow]
  linarith only [h₁, mul_le_mul_of_nonneg_right h₂ hl]

theorem separated_dependent {a b : ℂ}
    (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) (hc : dependent a b)
    {F : MvPolynomial (Fin 2) Coeff} (hF : F ≠ 0) :
    ∃ (C : ℝ) (k D : ℕ), 0 < C ∧ ∀ {x y : ℂ} {N : ℕ}, 0 < N → Correspondence N x y →
      MvPolynomial.aeval ![x, y] F = 0 → (∀ n, 0 < n → n ≤ D → ¬ Correspondence n x y) →
        1 ≤ Real.exp (C*(1+Real.log (N:ℝ))^k) * max ‖x-a‖ ‖y-b‖ := by
  by_cases h₁ : a ∈ Andre.singular
  · by_cases h₂ : b ∈ Andre.singular
    · obtain ⟨C, k, D, hC, h⟩ := separated h₁ h₂ hF
      obtain ⟨A, hA, he⟩ := polynomial_exp hC k
      refine ⟨A, 1, D, hA, fun hn hm hf hd => (h hn hm hf hd).trans ?_⟩
      rw [pow_one]
      exact mul_le_mul_of_nonneg_right (he _ (Nat.one_le_cast.mpr hn)) (by positivity)
    obtain ⟨C, hC, h⟩ := Ordinary.separated_mixed hb h₂ h₁
    refine ⟨C, 72, 0, hC, fun hn hm _ _ => ?_⟩
    rw [max_comm]
    exact h hn (Node.correspondence_symm hn hm)
  by_cases h₂ : b ∈ Andre.singular
  · obtain ⟨C, hC, h⟩ := Ordinary.separated_mixed ha h₁ h₂
    exact ⟨C, 72, 0, hC, fun hn hm _ _ => h hn hm⟩
  obtain ⟨C, D, hC, hD, h⟩ := Ordinary.separated_related ha h₁ ((hc.resolve_left h₁).resolve_left h₂)
  exact ⟨C, 72, D, hC, fun hn hm _ hd => h hn hm (hd D hD le_rfl)⟩

end
end ZilberPink.Legendre.CM.Disk

/-!
## From local separation to height on a modular curve

Keep the dependence on the determinant uniform over the complex places by
conjugating the equation together with both limits. The finitely many excluded
correspondences cut a finite set out of the curve under generic independence.
An integral limit for the partner of the moving pole controls the finite places.
-/

namespace ZilberPink.Legendre.CM.PoleLimits

open Set MvPolynomial IncidenceCount Node.HeckeTarget
open private map_plane finite_equations from ZilberPink.HeckeRatio.AtInfinity
noncomputable section

/-- The allowed exponents are parametrized by a nondecreasing sequence. A
constant sequence gives a fixed exponent at every complex place. -/
def PlaneSeparation (r : ℕ → ℕ) (a b : ℂ) : Prop :=
  ∀ {P : MvPolynomial (Fin 2) Coeff}, P ≠ 0 →
    ∃ (C : ℝ) (k D : ℕ), 0 < C ∧ ∀ {x y : ℂ} {N : ℕ}, 0 < N → Correspondence N x y →
      aeval ![x, y] P = 0 → (∀ n, 0 < n → n ≤ D → ¬ Correspondence n x y) →
        1 ≤ Real.exp (C * (1 + Real.log (N : ℝ)) ^ r k) * max ‖x - a‖ ‖y - b‖

variable {r : ℕ → ℕ}

private theorem plane_separation {m l : ℕ} (a : Fin m → ℂ) (b : Fin l → ℂ)
    (ha : ∀ i, IsAlgebraic ℚ (a i)) (hb : ∀ j, IsAlgebraic ℚ (b j)) (hrm : Monotone r)
    (sep : ∀ i j (σ : ℂ ≃+* ℂ), PlaneSeparation r (σ (a i)) (σ (b j)))
    {P : MvPolynomial (Fin 2) Coeff} (hP : P ≠ 0) :
    ∃ (C : ℝ) (k D : ℕ), 1 ≤ C ∧ ∀ {u v : ℂ} {N : ℕ}, 0 < N → Correspondence N u v →
      aeval ![u, v] P = 0 → (∀ n, 0 < n → n ≤ D → ¬ Correspondence n u v) →
      ∀ σ : ℂ ≃+* ℂ, (∀ i, 1 ≤ Real.exp (C * (1 + Real.log (N : ℝ)) ^ r k) * ‖σ (u - a i)‖) ∨
        (∀ j, 1 ≤ Real.exp (C * (1 + Real.log (N : ℝ)) ^ r k) * ‖σ (v - b j)‖) := by
  let S := {p : MvPolynomial (Fin 2) Coeff × ℂ × ℂ |
    ∃ i j, ∃ σ : ℂ ≃+* ℂ, p = (map (restrictAut σ) P, σ (a i), σ (b j))}
  have hs : S.Finite := by
    apply ((finite_equations P).prod
      ((finite_iUnion fun i => finite_conjugates (ha i)).prod (finite_iUnion fun j => finite_conjugates (hb j)))).subset
    rintro p ⟨i, j, σ, rfl⟩
    exact ⟨mem_range_self σ, mem_iUnion_of_mem i (mem_range_self σ),
      mem_iUnion_of_mem j (mem_range_self σ)⟩
  have : Finite S := hs.to_subtype
  have hp (p : S) : ∃ (T : ℝ) (k D : ℕ), 0 < T ∧ ∀ {u v : ℂ} {N : ℕ},
      0 < N → Correspondence N u v → aeval ![u, v] p.val.1 = 0 →
      (∀ n, 0 < n → n ≤ D → ¬ Correspondence n u v) →
        1 ≤ Real.exp (T * (1 + Real.log (N : ℝ)) ^ r k) * max ‖u - p.val.2.1‖ ‖v - p.val.2.2‖ := by
    obtain ⟨i, j, σ, he⟩ := p.property
    rw [he]
    apply sep i j σ
    rw [← support_nonempty, support_map_of_injective P (restrictAut σ).injective]
    exact support_nonempty.mpr hP
  choose T e d hT ht using hp
  obtain ⟨C, hC⟩ := Finite.exists_le T
  obtain ⟨k, hk⟩ := Finite.exists_le e
  obtain ⟨D, hD⟩ := Finite.exists_le d
  refine ⟨max C 1, k, D, le_max_right .., fun {u v N} hn he hr hl σ => ?_⟩
  by_contra! hz
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hz
  let p : S := ⟨_, i, j, σ, rfl⟩
  have hw := ht p hn (he.map hn σ)
    (by change aeval ![σ u, σ v] (map (restrictAut σ) P) = 0
        rw [map_plane, hr, map_zero])
    (fun n hn hnd he => hl n hn (hnd.trans (hD p)) (by simpa using he.map hn σ.symm))
  change 1 ≤ Real.exp (T p * (1 + Real.log (N : ℝ)) ^ r (e p)) * max ‖σ u - σ (a i)‖ ‖σ v - σ (b j)‖ at hw
  rw [← map_sub, ← map_sub] at hw
  have hN : 1 ≤ 1 + Real.log (N : ℝ) :=
    le_add_of_nonneg_right (Real.log_nonneg (Nat.one_le_cast.mpr hn))
  have hc := Real.exp_le_exp.mpr (mul_le_mul ((hC p).trans (le_max_left C 1))
    (pow_le_pow_right₀ hN (hrm (hk p))) (by positivity) (by positivity))
  have hl := hw.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [mul_max_of_nonneg _ _ (by positivity)] at hl
  exact (not_le_of_gt (max_lt hi hj)) hl

theorem plane_bound {F G : Fiber}
    (hf : ∀ i, IsAlgebraic ℚ (F.a i)) (hg : ∀ j, IsAlgebraic ℚ (G.a j)) (hr : Monotone r)
    (sep : ∀ i j (σ : ℂ ≃+* ℂ), PlaneSeparation r (σ (F.a i)) (σ (G.a j)))
    {P : MvPolynomial (Fin 2) Coeff} (hP : P ≠ 0) :
    ∃ (C : ℝ) (k D : ℕ), 1 ≤ C ∧ ∀ {x u v : ℂ} {N : ℕ},
      F.On x u → G.On x v → 0 < N → Correspondence N u v → aeval ![u, v] P = 0 →
      (∀ n, 0 < n → n ≤ D → ¬ Correspondence n u v) →
      ∀ σ : ℂ ≃+* ℂ, ‖σ x‖ ≤ Real.exp (C * (1 + Real.log (N : ℝ)) ^ r k) := by
  obtain ⟨A, hA, ha⟩ := F.away hf
  obtain ⟨B, hB, hb⟩ := G.away hg
  obtain ⟨C, k, D, hC, hc⟩ := plane_separation F.a G.a hf hg hr sep hP
  let m := max F.m G.m
  let U := max A B
  have hU : 1 ≤ U := hA.trans (le_max_left ..)
  refine ⟨U + m * C, k, D, hU.trans (le_add_of_nonneg_right (by positivity)), ?_⟩
  intro x u v N hxu hxv hN he hp hl σ
  let L := (1 + Real.log (N : ℝ)) ^ r k
  have hL : 1 ≤ L :=
    one_le_pow₀ (le_add_of_nonneg_right (Real.log_nonneg (Nat.one_le_cast.mpr hN)))
  let T := Real.exp (C * L)
  have ht : 1 ≤ T := Real.one_le_exp (by positivity)
  have hm : max ‖σ x‖ 1 ≤ max A B * T ^ m := by
    rcases hc hN he hp hl σ with h₁ | h₂
    · exact (ha σ hxu ht h₁).trans (mul_le_mul (le_max_left ..)
        (pow_le_pow_right₀ ht (le_max_left ..)) (by positivity) (by positivity))
    exact (hb σ hxv ht h₂).trans (mul_le_mul (le_max_right ..)
      (pow_le_pow_right₀ ht (le_max_right ..)) (by positivity) (by positivity))
  refine (le_max_left _ 1).trans (hm.trans ?_)
  change U * Real.exp (C * L) ^ m ≤ Real.exp ((U + m * C) * L)
  rw [add_mul, mul_assoc, Real.exp_add, Real.exp_nat_mul]
  refine mul_le_mul_of_nonneg_right ((le_mul_of_one_le_right (by positivity) hL).trans ?_) (by positivity)
  linarith only [Real.add_one_le_exp (U * L)]

open Precision.LineApprox in
theorem height_of_orbit (K : IntermediateField ℚ ℂ) [NumberField K] (x : K)
    {D : ℕ} (hD : 0 < D) (hd : IsIntegral ℤ ((D : ℂ) * (x : ℂ)))
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ σ : ℂ ≃+* ℂ, ‖σ (x : ℂ)‖ ≤ Real.exp B) :
    absoluteHeight x ≤ Real.log (D : ℝ) + B := by
  apply DiscPart.height_scaled K x D (by exact_mod_cast hD.ne') ((integralClosure ℤ ℂ).natCast_mem D)
    hd (add_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hD)) hB)
  intro σ
  rw [map_natCast, Complex.norm_natCast, Real.exp_add, Real.exp_log (by positivity)]
  exact mul_le_mul_of_nonneg_left (max_le (hb σ) (Real.one_le_exp hB)) (by positivity)

end
end ZilberPink.Legendre.CM.PoleLimits

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Factors DisjointCusp TriangleCusp ConjugateCount ModelObj IncidenceCount
open Precision.LineApprox CM.PoleLimits CM.Node.HeckeTarget
open private log_power_le_rpow absorb_index from ZilberPink.HeckeRatio.Absorption
noncomputable section

variable {k : ℕ} {Y : Subvariety (power k).X} {i j u v : Fin k}

theorem projection_equation (hd : sdim Y ≤ 1) (u v : Fin k) :
    ∃ P : MvPolynomial (Fin 2) Coeff, P ≠ 0 ∧ ∀ x ∈ (Y : Set (power k).X),
      IsAlgebraic ℚ (invariant x u) → IsAlgebraic ℚ (invariant x v) →
        MvPolynomial.aeval ![invariant x u, invariant x v] P = 0 := by
  let f := origin.slot line k ∘ ![u, v]
  have hf (l) : (power k).M.RegularInCharts line.M (f l) := origin.slot_regular line k _
  obtain ⟨p, hp, he⟩ := exists_j_relation hf (Y := Y) (by omega : sdim Y < 2)
  let τ := algebraMap Coeff ℂ
  have hn : ∃ z, MvPolynomial.eval (τ ∘ z) p ≠ 0 := by
    by_contra! h
    apply hp
    apply MvPolynomial.funext_set (fun _ => range τ) (fun _ => infinite_range_of_injective τ.injective)
    intro w hw
    choose z hz using fun i => hw i (mem_univ _)
    rw [← show τ ∘ z = w from funext hz, h, map_zero]
  obtain ⟨z, hz⟩ := hn
  rw [ne_eq, ← Module.forall_dual_apply_eq_zero_iff Coeff] at hz
  push Not at hz
  obtain ⟨l, hl⟩ := hz
  obtain ⟨q, hq, _⟩ := Arithmetic.exists_diffTest_of_linear l p
  refine ⟨q, ?_, fun x hx hu hv => ?_⟩
  · intro h
    apply hl
    rw [← hq, h, map_zero]
  let w : Fin 2 → Coeff :=
    ![⟨invariant x u, mem_algebraicClosure_iff.mpr hu⟩,
      ⟨invariant x v, mem_algebraicClosure_iff.mpr hv⟩]
  have hw : τ ∘ w = ![invariant x u, invariant x v] := by ext l; fin_cases l <;> rfl
  have hw' : τ ∘ w = js f x := by ext l; fin_cases l <;> rfl
  rw [← hw, MvPolynomial.aeval_def, ← MvPolynomial.eval₂_comp, hq, hw', he x hx, map_zero, map_zero]

theorem bounded_matches (hd : sdim Y ≤ 1) (huv : u ≠ v)
    (hr : (TriangleCusp.joint k).V.data.a Y = k) (D : ℕ) :
    {x ∈ (Y : Set (power k).X) | ∃ n, 0 < n ∧ n ≤ D ∧
      CM.Correspondence n (invariant x u) (invariant x v)}.Finite := by
  let S := fun n => (Y : Set (power k).X) ∩ {x | CM.Correspondence n (invariant x u) (invariant x v)}
  have h (n : ℕ) (hn : n ∈ Ioc 0 D) : (S n).Finite := by
    apply (power k).M.finite_proper_curve hd (Y.isClosed.inter (closed_pair (origin.slot_regular line k) hn.1 u v))
      inter_subset_left
    obtain ⟨b, hb, hfree⟩ := free_of_full hr
    exact fun hs => hfree.2 u v huv ((matched_iff b u v).mpr ⟨n, hn.1, (hs hb).2⟩)
  apply ((finite_Ioc 0 D).biUnion h).subset
  rintro x ⟨hx, n, hn, hl, he⟩
  exact mem_iUnion₂.mpr ⟨n, ⟨hn, hl⟩, hx, he⟩

variable {r : ℕ → ℕ}

/-- The scalar may be any function on the curve. Only its algebraic values
satisfying both fiber equations are used. -/
theorem curve_bound (hd : sdim Y ≤ 1) (huv : u ≠ v)
    (hr : (TriangleCusp.joint k).V.data.a Y = k) (t : (power k).X → ℂ)
    {F G : Fiber} (hf : ∀ a, IsAlgebraic ℚ (F.a a)) (hg : ∀ b, IsAlgebraic ℚ (G.a b))
    (hm : Monotone r) (sep : ∀ a b (σ : ℂ ≃+* ℂ), PlaneSeparation r (σ (F.a a)) (σ (G.a b))) :
    ∃ (C : ℝ) (e : ℕ), 1 ≤ C ∧ ∀ x ∈ (Y : Set (power k).X), IsAlgebraic ℚ (t x) →
      IsAlgebraic ℚ (invariant x u) → F.On (t x) (invariant x u) → G.On (t x) (invariant x v) →
      ∀ {N : ℕ}, 0 < N → CM.Correspondence N (invariant x u) (invariant x v) →
        ∀ σ : ℂ ≃+* ℂ, ‖σ (t x)‖ ≤ Real.exp (C * (1 + Real.log (N : ℝ)) ^ r e) := by
  obtain ⟨P, hP, hp⟩ := projection_equation hd u v
  obtain ⟨C, e, D, hC, hc⟩ := plane_bound hf hg hm sep hP
  let E := {x ∈ (Y : Set (power k).X) | ∃ n, 0 < n ∧ n ≤ D ∧
    CM.Correspondence n (invariant x u) (invariant x v)}
  let S := {x ∈ E | IsAlgebraic ℚ (t x)}
  have hS : S.Finite := (bounded_matches hd huv hr D).subset (fun _ hx => hx.1)
  obtain ⟨B, hB⟩ := ((hS.biUnion (fun x hx => finite_conjugates hx.2)).image norm).bddAbove
  refine ⟨max C B, e, hC.trans (le_max_left ..), ?_⟩
  intro x hx ht hu hxu hxv N hN he σ
  let L := (1 + Real.log (N : ℝ)) ^ r e
  have hL : 1 ≤ L :=
    one_le_pow₀ (le_add_of_nonneg_right (Real.log_nonneg (Nat.one_le_cast.mpr hN)))
  by_cases hi : x ∈ E
  · have hb : ‖σ (t x)‖ ≤ B := hB ⟨_, mem_iUnion₂.mpr ⟨x, ⟨hi, ht⟩, σ, rfl⟩, rfl⟩
    refine hb.trans ((le_max_right C B).trans ((le_mul_of_one_le_right (by positivity) hL).trans ?_))
    linarith only [Real.add_one_le_exp (max C B * L)]
  have hv := IsogenyHeight.algebraic_of_correspondence hu hN he
  refine (hc hxu hxv hN he (hp x hx hu hv) (fun n hn hnd h => hi ⟨hx, n, hn, hnd, h⟩) σ).trans ?_
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left ..) (zero_le_one.trans hL))

theorem absorb_polylog {A C : ℝ} (hA : 1 ≤ A) (hC : 0 ≤ C) (b e : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ d h N : ℝ, 1 ≤ d → 0 ≤ h → 1 ≤ N →
      N ≤ (A * d * (1 + h)) ^ b → h ≤ C * (1 + Real.log N) ^ e →
      h ≤ M * d ∧ h ≤ M * (1 + Real.log d) ^ e := by
  obtain ⟨ε, hε, ha⟩ := absorb_index A hA b
  obtain ⟨B, hB, hb⟩ := log_power_le_rpow e hε
  obtain ⟨U, hU, hu⟩ := ha (C * B) 0
  let T := A * (1 + U)
  have hT : 1 ≤ T := one_le_mul_of_one_le_of_one_le hA (le_add_of_nonneg_right hU)
  have hlog := Real.log_nonneg hT
  let V := 1 + b * (Real.log T + 2)
  have hV : 0 ≤ V := by unfold V; positivity
  refine ⟨max U (C * V ^ e), hU.trans (le_max_left ..), ?_⟩
  intro d h N hd hh hN hn hc
  have hh' : h ≤ U * d := by
    have ht := hc.trans (mul_le_mul_of_nonneg_left (hb _ hN) hC)
    simpa using hu d h N hd hh hN hn (by simpa [mul_assoc] using ht)
  refine ⟨hh'.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)), ?_⟩
  have hnd : N ≤ (T * d ^ 2) ^ b := by
    refine hn.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    rw [show T * d ^ 2 = A * d * ((1 + U) * d) by unfold T; ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [hd, hh']) (by positivity)
  have hd' := Real.log_nonneg hd
  have hN' := Real.log_nonneg hN
  have he : 1 + Real.log N ≤ V * (1 + Real.log d) := by
    have h := Real.log_le_log (by positivity) hnd
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat] at h
    unfold V
    linarith only [h, hd', Nat.cast_nonneg (α := ℝ) b,
      mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) b) hlog) hd']
  calc
    _ ≤ C * (1 + Real.log N) ^ e := hc
    _ ≤ C * (V * (1 + Real.log d)) ^ e :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he _) hC
    _ ≤ _ := by rw [mul_pow, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

end
end ZilberPink.Legendre.ModularValuation

/-!
## Control at every embedding
-/

namespace ZilberPink.Legendre.CM.PoleLimits

open Node.HeckeTarget
noncomputable section

theorem limit_separation {F G : Fiber}
    (hf : ∀ i, IsAlgebraic ℚ (F.a i)) (hg : ∀ j, IsAlgebraic ℚ (G.a j))
    (hr : ∀ i j, Disk.LimitPair (F.a i) (G.a j)) (i j) (σ : ℂ ≃+* ℂ) :
    PlaneSeparation id (σ (F.a i)) (σ (G.a j)) := by
  intro P hP
  have ha := (hf i).algHom σ.toRingHom.toRatAlgHom
  have hb := (hg j).algHom σ.toRingHom.toRatAlgHom
  rcases hr i j with h | h
  · exact Disk.separated_dependent ha hb (h.map σ) hP
  by_cases hc : σ (F.a i) ∈ Andre.singular
  · exact Disk.separated_dependent ha hb (.inl hc) hP
  obtain ⟨C, hC, he⟩ := Ordinary.separated_conjugate ha hc (h σ)
  exact ⟨C, 72, 0, hC, fun hn hm _ _ => he hn hm⟩

end
end ZilberPink.Legendre.CM.PoleLimits
