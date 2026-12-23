import ZilberPink.Reciprocal.Denominator
import ZilberPink.PlaneCurves.Remaining
import ZilberPink.PlaneCurves.Separation

/-!
# Height and finiteness for modular invariants satisfying a reciprocal equation
-/

/-!
## A reciprocal relation at all archimedean places

Only the curve equation uses a reciprocal. The ordinary modular
match relates the two classical invariants throughout.
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget
open Set MvPolynomial Precision.LineApprox ConjugateCount IncidenceCount
open private map_plane finite_equations from ZilberPink.HeckeRatio.AtInfinity
noncomputable section

def ReciprocalBound (k : ℂ) (F : MvPolynomial (Fin 2) Coeff) (C : ℝ) (e : ℕ) : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (x y : K) {N : ℕ},
    0 < N → (y:ℂ) ≠ k → aeval ![(x:ℂ), ((y:ℂ)-k)⁻¹] F = 0 → Correspondence N ((x:ℂ)+768) ((y:ℂ)+768) →
    (x:ℂ)+768 ∉ Andre.singular →
    Real.log (max ‖(x:ℂ)‖ 1) ≤ C*((Module.finrank ℚ K:ℝ)*(1+Real.log N))^e

theorem reciprocal_orbit (k : ℂ) (F : MvPolynomial (Fin 2) Coeff) (d : ℕ) (h : PureTerms F d)
    (hk : IsAlgebraic ℚ k)
    (ha : ∀ G u, PureTerms G d → IsAlgebraic ℚ u →
      ∃ (C : ℝ) (e : ℕ), 1 ≤ C ∧ ReciprocalBound u G C e) :
    ∃ (C : ℝ) (e : ℕ), 1 ≤ C ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (x y : K) {N : ℕ},
      0 < N → (y:ℂ) ≠ k → aeval ![(x:ℂ), ((y:ℂ)-k)⁻¹] F = 0 → Correspondence N ((x:ℂ)+768) ((y:ℂ)+768) →
      (x:ℂ)+768 ∉ Andre.singular → ∀ σ : ℂ ≃+* ℂ,
        ‖σ (x:ℂ)‖ ≤ Real.exp (C*((Module.finrank ℚ K:ℝ)*(1+Real.log N))^e) := by
  let f := fun σ : ℂ ≃+* ℂ => (map (restrictAut σ) F, σ k)
  have hfin : (range f).Finite := ((finite_equations F).prod (finite_conjugates hk)).subset (by
    rintro _ ⟨σ, rfl⟩
    exact ⟨mem_range_self σ, ⟨σ, rfl⟩⟩)
  letI := hfin.to_subtype
  have hg (G : range f) : ∃ (C : ℝ) (e : ℕ), 1 ≤ C ∧ ReciprocalBound G.val.2 G.val.1 C e := by
    obtain ⟨σ, hσ⟩ := G.property
    rw [←hσ]
    exact ha _ _ (PureTerms.map h σ) (hk.isIntegral.map σ.toRingHom.toRatAlgHom).isAlgebraic
  choose a b ha hb using hg
  obtain ⟨C, hC⟩ := Finite.exists_le a
  obtain ⟨e, he⟩ := Finite.exists_le b
  have hC' : 1 ≤ C := (ha ⟨f (RingEquiv.refl ℂ), mem_range_self _⟩).trans (hC _)
  refine ⟨C, e, hC', fun K _ x y {N} hN hn hh hr ho σ => ?_⟩
  let G : range f := ⟨f σ, mem_range_self σ⟩
  let φ := σ.toRingHom.toRatAlgHom
  let L := K.map φ
  let g := K.equivMap φ
  have : FiniteDimensional ℚ L := g.toLinearEquiv.finiteDimensional
  have : NumberField L := NumberField.of_module_finite ℚ L
  have hdeg : Module.finrank ℚ K = Module.finrank ℚ L := g.toLinearEquiv.finrank_eq
  have hs (u : K) : (g u:ℂ)+768 = σ ((u:ℂ)+768) := by rw [map_add, map_ofNat]; rfl
  have hv := hb G L (g x) (g y) hN (σ.injective.ne hn)
    (by change aeval ![σ (x:ℂ), (σ (y:ℂ)-σ k)⁻¹] (map (restrictAut σ) F) = 0
        rw [← map_sub, ← map_inv₀, map_plane, hh, map_zero])
    (by rw [hs, hs]; exact hr.map hN σ) (by rw [hs]; exact ordinary_conjugate ho σ)
  rw [←hdeg] at hv
  change Real.log (max ‖σ (x:ℂ)‖ 1) ≤ _ at hv
  have h₃ : (1:ℝ) ≤ Module.finrank ℚ K := Nat.one_le_cast.mpr Module.finrank_pos
  have h₄ := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hN)
  have h₅ : 1 ≤ (Module.finrank ℚ K:ℝ)*(1+Real.log N) :=
    one_le_mul_of_one_le_of_one_le h₃ (le_add_of_nonneg_right h₄)
  refine (le_max_left _ 1).trans ((Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_right _ _))).mp ?_)
  exact hv.trans (mul_le_mul (hC G) (pow_le_pow_right₀ h₅ (he G)) (by positivity) (by positivity))

/-- Use classical invariants as the arguments of the height test. -/
def reciprocalRelation (k : ℂ) (F : MvPolynomial (Fin 2) Coeff) (x y : ℂ) : Prop :=
  y - 768 ≠ k ∧ aeval ![x - 768, (y - 768 - k)⁻¹] F = 0

theorem reciprocal_field (k : ℂ) (F : MvPolynomial (Fin 2) Coeff) {d : ℕ}
    (h : PureTerms F d) (hk : IsAlgebraic ℚ k) :
    ∃ D : ℕ, ∀ {x y : ℂ}, IsAlgebraic ℚ x → reciprocalRelation k F x y →
      ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K),
        Module.finrank ℚ K ≤ D * (minpoly ℚ x).natDegree ∧ x ∈ K ∧ y ∈ K := by
  obtain ⟨D, hD⟩ := plane_field F h.degree_le h.second
  let T := IntermediateField.adjoin ℚ {k}
  have : FiniteDimensional ℚ T := IntermediateField.adjoin.finiteDimensional hk.isIntegral
  refine ⟨Module.finrank ℚ T * D, fun {x y} hx hy => ?_⟩
  obtain ⟨K, hK, hd, hm, ht⟩ := hD (y := (y - 768 - k)⁻¹ + 768) hx
    (by rw [add_sub_cancel_right]; exact hy.2)
  have hi := K.inv_mem (K.sub_mem ht (K.natCast_mem 768))
  change ((y - 768 - k)⁻¹ + 768 - 768)⁻¹ ∈ K at hi
  rw [add_sub_cancel_right, inv_inv] at hi
  letI := hK
  let E := T ⊔ K
  have he : K ≤ E := le_sup_right
  have hk' : k ∈ E := (show T ≤ E from le_sup_left) (IntermediateField.mem_adjoin_simple_self ℚ k)
  refine ⟨E, NumberField.of_module_finite ℚ E, ?_, he hm, ?_⟩
  · rw [mul_assoc]
    exact (IntermediateField.finrank_sup_le T K).trans (Nat.mul_le_mul_left _ hd)
  simpa using E.add_mem (E.add_mem (he hi) hk') (E.natCast_mem 768)

theorem reciprocal_subpower (k : ℂ) (F : MvPolynomial (Fin 2) Coeff) {d : ℕ}
    (h : PureTerms F d)
    (hk : IsAlgebraic ℚ k)
    (ha : ∀ G u, PureTerms G d → IsAlgebraic ℚ u →
      ∃ (C : ℝ) (e : ℕ), 1 ≤ C ∧ ReciprocalBound u G C e)
    (hi : ∃ (D : ℝ) (m : ℕ), 0 ≤ D ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (x y : K) (N : ℕ),
      0 < N → reciprocalRelation k F x y → Correspondence N x y → (x : ℂ) ∉ Andre.singular →
      ∃ b : ℕ, 0 < b ∧ IsIntegral ℤ ((b : ℂ) * ((x : ℂ) - 768)) ∧
        Real.log (b : ℝ) ≤ D * ((Module.finrank ℚ K : ℝ)*(1+Real.log N))^m) :
    SubpowerMatch (reciprocalRelation k F) := by
  obtain ⟨C, e, hC, hE⟩ := reciprocal_orbit k F d h hk ha
  obtain ⟨D, m, hD, hi⟩ := hi
  intro ε _
  refine ⟨D+C, max m e, by positivity, fun K _ x y N hp hN hm ho => ?_⟩
  let s := x-768
  let t := y-768
  have hs : (s : ℂ)+768 = x := sub_add_cancel _ _
  have ht : (t : ℂ)+768 = y := sub_add_cancel _ _
  let X := (Module.finrank ℚ K : ℝ)*(1+Real.log N)
  have hX : 1 ≤ X := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr Module.finrank_pos)
    (le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hN)))
  obtain ⟨b, hb, hb', hk'⟩ := hi K x y N hN hp hm ho
  have h := hE K s t hN hp.1 hp.2 (by rwa [hs, ht]) (hs ▸ ho)
  have hz : 0 ≤ C*X^e := by positivity
  have hi : IsIntegral ℤ (b : ℂ) := by simpa using isIntegral_algebraMap (A := ℂ) (x := (b : ℤ))
  have hh := DiscPart.height_scaled K s (b : ℂ) (Nat.cast_ne_zero.mpr hb.ne') hi hb'
    (show 0 ≤ D*X^m + C*X^e by positivity) (fun σ => by
      rw [map_natCast, Complex.norm_natCast, Real.exp_add]
      exact mul_le_mul ((Real.log_le_iff_le_exp (Nat.cast_pos.mpr hb)).mp hk')
        (max_le (h σ) (Real.one_le_exp hz)) (by positivity) (by positivity))
  refine hh.trans (le_trans ?_ (le_add_of_nonneg_right (by positivity)))
  change D*X^m + C*X^e ≤ (D+C)*X^(max m e)
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (le_max_left ..)) hD)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (le_max_right ..)) (by positivity))

end
end ZilberPink.Legendre.CM.Node.HeckeTarget

/-!
## Degree and height at an ordinary modular match

Write x and y for the two classical j-invariants. The equation
involves x−768 and 1/(y−a). Both a and the coefficients may be
complex. The two pure terms of highest degree must occur.
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget
open MvPolynomial Precision.LineApprox ConjugateCount IncidenceCount
noncomputable section
variable {d : ℕ}

private theorem arch_bound (G : MvPolynomial (Fin 2) Coeff) (u : ℂ)
    (hG : PureTerms G d) (hu : IsAlgebraic ℚ u) :
    ∃ (C : ℝ) (e : ℕ), 1 ≤ C ∧ ReciprocalBound u G C e := by
  obtain ⟨D, A, hD, _, hs⟩ := reciprocal_weights G hG.positive hG.degree_le hG.first hu
  obtain ⟨C, e, hC, h⟩ := plane_reciprocal_archimedean G hG hu hD A
  exact ⟨C, e, hC, fun K _ x y {N} hN hy hp => h K x y hN hp (hs hy hp)⟩

theorem reciprocal_poly_height (F : MvPolynomial (Fin 2) ℂ) (a : ℂ)
    (hd : 0 < d) (ht : F.totalDegree ≤ d)
    (hx : F.coeff (Finsupp.single 0 d) ≠ 0) (hy : F.coeff (Finsupp.single 1 d) ≠ 0) :
    ∃ (C : ℝ) (e : ℕ), ∀ x y : ℂ, y ≠ a → eval ![x - 768, (y - a)⁻¹] F = 0 →
      IsAlgebraic ℚ x → IsAlgebraic ℚ y → relatedJ x y → x ∉ Andre.singular → polyHeight C e x := by
  obtain ⟨G, t, hG, ht, hspec⟩ := reciprocal_specialize F (a-768) hd ht hx hy
  obtain ⟨D, hD, hden⟩ := reciprocal_denominator G hG ht
  have hb : SubpowerMatch (reciprocalRelation t G) := by
    refine reciprocal_subpower t G hG ht arch_bound ⟨D, 224, zero_le_one.trans hD, ?_⟩
    intro K _ x y N hN hr hc ho
    have hes (z : K) : ((z-768 : K) : ℂ)+768 = z := sub_add_cancel _ _
    exact hden K (x-768) (y-768) hN hr.1 hr.2 (by rwa [hes, hes]) (by rwa [hes])
  obtain ⟨C, e, he⟩ := hb.first (reciprocal_field t G hG ht)
  refine ⟨C, e, fun x y hya hf hu hw => he x y ?_ hu⟩
  have hc : IsAlgebraic ℚ (768 : ℂ) := by simpa using isAlgebraic_nat (R := ℚ) (A := ℂ) 768
  exact hspec _ _ (hu.sub hc) (hw.sub hc) (fun h => hya (sub_left_inj.mp h))
    (by rwa [show y-768-(a-768) = y-a by ring])

end
end ZilberPink.Legendre.CM.Node.HeckeTarget

namespace ZilberPink.IncidenceCount
open ConjugateCount MvPolynomial Legendre.CM.Node.HeckeTarget
open private ComplexRatio.exists_polyHeight ComplexRatio.larger from ZilberPink.RationalCurves.Height
noncomputable section

/-- Impose the equation only off the pole. On the pole the
second classical invariant is constant. -/
def Plane.ReciprocalPowers (R : ℂ → ℂ → Prop) : Prop :=
  ∃ (a : ℂ) (F : MvPolynomial (Fin 2) ℂ) (d : ℕ), 0 < d ∧ F.totalDegree ≤ d ∧
    F.coeff (Finsupp.single 0 d) ≠ 0 ∧ F.coeff (Finsupp.single 1 d) ≠ 0 ∧
    ∀ x y, R x y → y ≠ a → eval ![x - 768, (y - a)⁻¹] F = 0

theorem Plane.ReciprocalPowers.matched {R : ℂ → ℂ → Prop} (h : Plane.ReciprocalPowers R) :
    MatchedHeight R := by
  obtain ⟨a, F, d, hd, ht, hx, hy, hF⟩ := h
  obtain ⟨C, e, hC⟩ := reciprocal_poly_height F a hd ht hx hy
  obtain ⟨D, hD⟩ := ComplexRatio.exists_polyHeight e a
  refine ⟨max C D, e, ∅, Set.finite_empty, fun x y hxy _ hu hv hr ho => ?_⟩
  by_cases h : y = a
  · right
    subst y
    exact ComplexRatio.larger (hD hv) (le_max_right ..)
  exact .inl (ComplexRatio.larger (hC x y h (hF x y hxy h) hu hv hr ho) (le_max_left ..))

end
end ZilberPink.IncidenceCount

/-!
## A reciprocal quartic with an ordinary match

Write the two shifted invariants as u and v. The equation
u⁴ + v⁻⁴ = 257/16 has both pure fourth powers in the
reciprocal coordinates. Clearing denominators in u and v
leaves only the mixed term u⁴v⁴ in degree eight.
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget
open IncidenceCount MvPolynomial
open private correspondence_diag from ZilberPink.ModularCurves.Graph
noncomputable section

def quartic : MvPolynomial (Fin 2) ℂ := X 0 ^ 4 + X 1 ^ 4 - C (257/16)

theorem quartic_degree : quartic.totalDegree ≤ 4 := by
  unfold quartic
  apply (totalDegree_sub ..).trans
  apply max_le
  · exact (totalDegree_add ..).trans (by simp)
  simp

theorem quartic_coeff (i : Fin 2) : quartic.coeff (Finsupp.single i 4) = 1 := by
  have e : (Finsupp.single (0 : Fin 2) 4 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 4 := by
    intro h
    have := DFunLike.congr_fun h 0
    simp at this
  have h (j : Fin 2) : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single j 4 := by
    intro he
    have := DFunLike.congr_fun he j
    simp at this
  fin_cases i <;> simp [quartic, X_pow_eq_monomial, coeff_monomial, coeff_C, e, Ne.symm e, h]

/-- The level-one match occurs at a nonintegral rational invariant. -/
theorem quartic_ordinary_match :
    let j : ℂ := 1537/2
    j ≠ 768 ∧ eval ![j-768, (j-768)⁻¹] quartic = 0 ∧
      IsAlgebraic ℚ j ∧ relatedJ j j ∧ j ∉ Andre.singular := by
  intro j
  refine ⟨by norm_num [j], by norm_num [quartic, j], ?_, ⟨1, by decide, correspondence_diag _⟩, fun h => ?_⟩
  · simpa [j] using isAlgebraic_algebraMap (A := ℂ) (1537/2 : ℚ)
  have h' : IsIntegral ℤ (1537/2 : ℚ) := (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp
    (by simpa [j] using PoleLimits.singular_integral h)
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral h'
  have he : (m : ℚ)*2 = 1537 := by rw [show (m : ℚ) = 1537/2 from hm]; norm_num
  have hh : m*2 = 1537 := by exact_mod_cast he
  omega

end
end ZilberPink.Legendre.CM.Node.HeckeTarget

/-!
## Finiteness on curves with a reciprocal projection

On three modular coordinates one projected equation suffices.
On four coordinates it suffices for one of two specified
disjoint matches. The latter assertion concerns only those
simultaneous matches.
-/

namespace ZilberPink.IncidenceCount
open Function
noncomputable section
variable {X : Type} {u : X → Fin 3 → ℂ} {A : Set X}

theorem MatchedHeight.Tests.three {i j : Fin 3} (hn : i ≠ j)
    (h : MatchedHeight (HeightGap.Values u A i j)) : MatchedHeight.Tests u A := by
  have inj {n : ℕ} (f : Fin n → Fin 3) (hf : HeightGap.Active u A f) : Injective f := by
    intro a b hab
    by_contra he
    obtain ⟨x, _, hx⟩ := (hf.2 _ _ he).unequal
    exact hx (congrArg (u x) hab)
  constructor
  · intro f hf
    have hs := Finite.surjective_of_injective (inj f hf)
    obtain ⟨a, rfl⟩ := hs i
    obtain ⟨b, rfl⟩ := hs j
    exact ⟨a, b, fun he => hn (congrArg f he), h⟩
  intro f hf
  have hle := Fintype.card_le_of_injective f (inj f hf)
  simp only [Fintype.card_fin] at hle
  omega

end
end ZilberPink.IncidenceCount

namespace ZilberPink.Legendre.ModularValuation
open Set Coordinates Factors DisjointCusp TriangleCusp IncidenceCount
noncomputable section

/-- In three classical invariants the curve and equation can both
have complex coefficients. There is no height cutoff. -/
theorem reciprocal_triple {C : Subvariety (target 3).X} (hc : sdim C ≤ 1)
    {i j : Fin 3} (hij : i ≠ j) (h : Plane.ReciprocalPowers (HeightGap.Values tupleJ (C : Set (target 3).X) i j)) :
    MatchCurve C := ⟨hc, MatchedHeight.Tests.three hij h.matched⟩

open CM.Node.HeckeTarget in
private theorem quartic_projection {R : ℂ → ℂ → Prop}
    (h : ∀ x y, R x y → y ≠ 768 → (x - 768)^4 + ((y - 768)⁻¹)^4 = 257/16) :
    Plane.ReciprocalPowers R := by
  refine ⟨768, quartic, 4, by decide, quartic_degree, by rw [quartic_coeff]; exact one_ne_zero,
    by rw [quartic_coeff]; exact one_ne_zero, ?_⟩
  intro x y hxy hy
  simpa only [quartic, map_sub, map_add, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
    Matrix.cons_val_zero, Matrix.cons_val_one, sub_eq_zero] using h x y hxy hy

/-- The first projected relation can be a reciprocal quartic.
There is no condition on the third coordinate. -/
theorem quartic_triple {C : Subvariety (target 3).X} (hc : sdim C ≤ 1)
    (h : ∀ z ∈ (C : Set (target 3).X), tupleJ z 1 ≠ 768 →
      (tupleJ z 0 - 768)^4 + ((tupleJ z 1 - 768)⁻¹)^4 = 257/16) :
    MatchCurve C := by
  apply reciprocal_triple (i := 0) (j := 1) hc (by decide)
  apply quartic_projection
  rintro x y ⟨z, hz, rfl, rfl⟩ hy
  exact h z hz hy

/-- One projected equation controls a given pair of disjoint matches. -/
theorem reciprocal_pairs {Y : Subvariety (power 4).X} (hd : sdim Y ≤ 1)
    (ha : Chow.DefinedOverAlgebraics (power 4).M.chow (Y : Set (power 4).X))
    (hr : (TriangleCusp.joint 4).V.data.a Y = 4) (hm : AllMoving Y)
    (h : Plane.ReciprocalPowers (pairValues Y 0 1) ∨ Plane.ReciprocalPowers (pairValues Y 2 3)) :
    (coincidences Y).Finite := by
  apply finite_pairs_of_test hd ha hr hm
  exact h.imp (fun h => .inl (finite_match_of_height hd ha hr hm (by decide) h.matched))
    (fun h => .inl (finite_match_of_height hd ha hr hm (by decide) h.matched))

end
end ZilberPink.Legendre.ModularValuation

/-!
## A finite set of excessive orbit losses on a curve
-/

namespace ZilberPink.Legendre.ModularValuation
open Set Coordinates Factors DisjointCusp TriangleCusp AffineLine ModelObj IncidenceCount
noncomputable section

/-- No arithmetic hypothesis on the input curve or equation is needed. -/
theorem reciprocal_optima {Y : Subvariety (power 3).X} (hd : sdim Y ≤ 1)
    {i j : Fin 3} (hij : i ≠ j) (h : Plane.ReciprocalPowers (pairValues Y i j)) :
    (optima (TriangleCusp.joint 3).V.data.e (inside (Y : Set (power 3).X))).Finite :=
  finite_curve_of_match_tests (ordinary_decomposition 3) (origin.slot_regular line 3)
    hd (MatchedHeight.Tests.three hij h.matched)

theorem quartic_loss {Y : Subvariety (power 3).X} (hd : sdim Y ≤ 1)
    (h : ∀ z ∈ (Y : Set (power 3).X),
      (257/16 - (invariant z 0 - 768)^4) * (invariant z 1 - 768)^4 = 1) :
    (DisjointCusp.below (TriangleCusp.joint 3).V Y).Finite := by
  apply (curve_iff (TriangleCusp.joint 3).V Y hd).mp
  apply reciprocal_optima (i := 0) (j := 1) hd (by decide)
  apply quartic_projection
  rintro x y ⟨z, hz, rfl, rfl⟩ hy
  rw [inv_pow, ← one_div, ← eq_sub_iff_add_eq', div_eq_iff (pow_ne_zero _ (sub_ne_zero.mpr hy))]
  exact (h z hz).symm

end
end ZilberPink.Legendre.ModularValuation
