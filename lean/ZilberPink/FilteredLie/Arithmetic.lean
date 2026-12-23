import ZilberPink.FilteredLie.Projectors
import ZilberPink.Isolation.Sections
import ZilberPink.PacketCurveDegree
import ZilberPink.PointBounds.Conjugates
import ZilberPink.BKUCases

/-!
# Arithmeticity and the point estimate on a curve
-/

/-!
## Arithmetic descent of special subvarieties

Only point ranks strictly below the generic rank need to be tested.
Rationality here concerns the transported Lie subspace in the
target Betti marking. The comparison matrix can be transcendental.
-/

namespace ZilberPink.Coordinates

open Set
noncomputable section

namespace Variation

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r) (hA : A.M.StableOverAlgebraics)

theorem invariant_of_rank_test
    (h : ∀ (σ : ArithmeticAut) x, V.pointOrbitRank x < V.data.a (whole A.X) →
      V.pointOrbitRank (hA.act σ x) ≤ V.pointOrbitRank x) (σ : ArithmeticAut) (x : A.X) :
    V.pointOrbitRank (hA.act σ x) = V.pointOrbitRank x := by
  have le (τ : ArithmeticAut) (y : A.X) : V.pointOrbitRank (hA.act τ y) ≤ V.pointOrbitRank y := by
    by_cases ht : V.pointOrbitRank y < V.data.a (whole A.X)
    · exact h τ y ht
    exact ((V.domain_isGreatest _).2 ⟨_, mem_univ _, rfl⟩).trans (le_of_not_gt ht)
  refine le_antisymm (le σ x) ?_
  simpa using le σ.symm (hA.act σ x)

/-- On any arithmetic model, descent of every special subvariety is
equivalent to a one-sided inequality only at exceptional points. -/
theorem special_defined_iff_rank_test :
    (∀ Y ∈ V.data.special, Chow.DefinedOverAlgebraics A.M.chow (Y : Set A.X)) ↔
      ∀ (σ : ArithmeticAut) x, V.pointOrbitRank x < V.data.a (whole A.X) →
        V.pointOrbitRank (hA.act σ x) ≤ V.pointOrbitRank x := by
  constructor
  · intro h σ x _
    obtain ⟨Y, hy, hx, he⟩ := V.exists_special_above A.smooth.1 (point x)
    have ht : hA.act σ x ∈ (Y : Set A.X) :=
      (hA.image_eq_of_definedOverAlgebraics (h Y hy) σ).le ⟨x, hx rfl, rfl⟩
    rw [←V.domain_point x, V.domain_eq_smooth A.smooth hx he.symm]
    exact (V.domain_isGreatest Y).2 ⟨_, ht, rfl⟩
  intro h Y hy
  exact V.special_defined_of_rank_invariant A.smooth hA (V.invariant_of_rank_test hA h) hy

end Variation

namespace Descent.ZariskiPresentation

open AffinePrincipal GradingProjector
variable {d r : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0} {V : Variation (obj p hp).M r}
    {J : PlaneVariation.Operation r} (T : ZariskiPresentation (hp := hp) V J)

/-- Test only automorphisms fixing every algebraic number and
only source points with strictly smaller Hodge domain dimension. -/
def RationalAtDrops : Prop :=
  ∀ (σ : ArithmeticAut) (x y : (obj p hp).X), σ ∘ coord x = coord y →
    V.pointOrbitRank x < V.data.a (whole (obj p hp).X) →
    RationalSpace (carried (T.transport x y σ.toRingEquiv) (V.pointLieSpace x))

variable (ha : PrimeChart.ArithmeticProjection.Algebraic p) (hr : T.RationalAtDrops)
include hr

theorem rank_invariant (σ : ArithmeticAut) (x : (obj p hp).X) :
    V.pointOrbitRank ((stable p ha hp).act σ x) = V.pointOrbitRank x := by
  let h := stable p ha hp
  apply V.invariant_of_rank_test (A := obj p hp) h _ σ x
  intro τ y hy
  have he : τ ∘ coord y = coord (h.act τ y) :=
    funext fun i => (congrFun (h.chart_act τ (nonzero p y)).2 i.succ).symm
  have ht := T.fixed_arithmetic τ
  exact pointRank_le_of_carried (B := obj p hp) (T.transport_det ht he)
    (T.transport_flags ht he) (hr τ y _ he hy)

include ha

theorem special_defined {Y : Subvariety (obj p hp).X} (hY : Y ∈ V.data.special) :
    Chow.DefinedOverAlgebraics (obj p hp).M.chow (Y : Set (obj p hp).X) :=
  V.special_defined_of_rank_invariant (obj p hp).smooth (stable p ha hp) (T.rank_invariant ha hr) hY

theorem optimum_defined {S : Set (obj p hp).X} (hS : Chow.DefinedOverAlgebraics (obj p hp).M.chow S)
    {Y : Subvariety (obj p hp).X} (hY : Y ∈ optima V.data.e (inside S)) :
    Chow.DefinedOverAlgebraics (obj p hp).M.chow (Y : Set (obj p hp).X) :=
  V.optimum_defined_of_rank_invariant (obj p hp).smooth (stable p ha hp) (T.rank_invariant ha hr) hS hY

end Descent.ZariskiPresentation
end
end ZilberPink.Coordinates

/-!
## Algebraicity from strict orbit losses at conjugate points

On a curve, strict drops are countable. If every arithmetic conjugate
of a scalar occurs as a parameter at such a drop, the scalar is
algebraic. The curve itself need not be arithmetic.
-/

namespace ZilberPink.Coordinates.Variation

open Set Function
noncomputable section

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r) {Y : Subvariety A.X}

theorem countable_curve_drops (hd : sdim Y ≤ 1) :
    {x ∈ (Y : Set A.X) | V.pointOrbitRank x < V.data.a Y}.Countable := by
  have hi : Injective (point : A.X → Subvariety A.X) :=
    fun _ _ he => singleton_injective (congrArg (fun Z : Subvariety A.X => (Z : Set A.X)) he)
  apply ((RankSections.countable_relative V Y).preimage hi).mono
  rintro x ⟨hx, ht⟩
  refine ⟨singleton_subset_iff.mpr hx, fun Z hz he => ?_⟩
  have hh : Z = Y := by
    by_contra hn
    have h₁ := sdim_strictMono A.smooth.1 he
    have h₂ := sdim_strictMono A.smooth.1 (lt_of_le_of_ne hz hn)
    have h₀ := A.point_dim x
    omega
  rwa [hh, V.domain_point]

/-- The function assigning a scalar to each point can be arbitrary. -/
theorem algebraic_of_curve_drops (hd : sdim Y ≤ 1) (f : A.X → ℂ) (t : ℂ)
    (h : ∀ σ : ArithmeticAut, ∃ y ∈ (Y : Set A.X),
      f y = σ t ∧ V.pointOrbitRank y < V.data.a Y) : IsAlgebraic ℚ t := by
  apply algebraic_of_countable_orbit
  apply ((V.countable_curve_drops hd).image f).mono
  rintro _ ⟨σ, rfl⟩
  obtain ⟨y, hy, he, ht⟩ := h σ
  exact ⟨y, ⟨hy, ht⟩, he⟩

end
end ZilberPink.Coordinates.Variation

/-!
## Conjugates over a coefficient field

For an algebraic tuple the pointwise stabilizer of K has a finite orbit.
Its cardinality controls the degree of the field generated by the tuple.
-/

namespace ZilberPink

open Module Set
noncomputable section

theorem tuple_degree_conjugate {d : ℕ} (σ : ℂ ≃+* ℂ) (x : Fin d → ℂ) :
    finrank ℚ (IntermediateField.adjoin ℚ (range (σ ∘ x))) =
      finrank ℚ (IntermediateField.adjoin ℚ (range x)) := by
  let f := σ.toRingHom.toRatAlgHom
  have h := ((IntermediateField.adjoin ℚ (range x)).equivMap f).toLinearEquiv.finrank_eq
  rw [IntermediateField.adjoin_map, ← range_comp] at h
  exact h.symm

/-- The same automorphism acts on all coordinates of each conjugate. -/
theorem tuple_orbit_over_field (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    {d : ℕ} {x : Fin d → ℂ} (hx : ∀ i, IsAlgebraic ℚ (x i)) :
    ∃ E : Finset (Fin d → ℂ), x ∈ E ∧
      finrank ℚ (IntermediateField.adjoin ℚ (range x)) ≤ E.card * finrank ℚ K ∧
      ∀ y, y ∈ E ↔ ∃ σ : ℂ ≃+* ℂ, (∀ c : ℂ, c ∈ K → σ c = c) ∧ σ ∘ x = y := by
  classical
  let O := {y | ∃ σ : ℂ ≃+* ℂ, (∀ c : ℂ, c ∈ K → σ c = c) ∧ σ ∘ x = y}
  let F := IntermediateField.adjoin ℚ (range x)
  letI := (finite_range x).to_subtype
  letI : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin
    (by rintro _ ⟨i, rfl⟩; exact (hx i).isIntegral)
  let z (i : Fin d) : F := ⟨x i, IntermediateField.subset_adjoin _ _ (mem_range_self i)⟩
  have ho : O.Finite := by
    refine (finite_range (fun φ : F →ₐ[ℚ] ℂ => φ ∘ z)).subset ?_
    rintro _ ⟨σ, _, rfl⟩
    exact ⟨σ.toRingHom.toRatAlgHom.comp F.val, rfl⟩
  refine ⟨ho.toFinset, ho.mem_toFinset.mpr ⟨RingEquiv.refl _, fun _ _ => rfl, rfl⟩,
    ?_, fun _ => ho.mem_toFinset⟩
  letI : NumberField K := NumberField.of_module_finite ℚ K
  obtain ⟨J, hJ, _, hj, hb⟩ := Precision.LineApprox.LocalPacket.Cluster.Curve.field_of_orbit
    (E := K) (x := x) (S := ho.toFinset) fun σ hσ =>
      ho.mem_toFinset.mpr ⟨σ, fun c hc => hσ ⟨c, hc⟩, rfl⟩
  letI := hJ
  have h : F ≤ J := IntermediateField.adjoin_le_iff.mpr (range_subset_iff.mpr hj)
  rw [mul_comm]
  exact (IntermediateField.finrank_le_of_le_right h).trans hb

end
end ZilberPink

/-!
## Arithmetic samples on a curve

Rationality of a transported point Lie algebra ensures that the
conjugate point also has high loss. The polynomial bound concerns
the least certificate denominator at each point. No bound on the transported
projector is needed.
-/

namespace ZilberPink.Coordinates.Variation
open Set Module GradingProjector
noncomputable section

variable {C : ModelObj} {r d : ℕ} (W : Variation C.M r)
    (K : IntermediateField ℚ ℂ) (f : C.X → Vec d)

/-- One parameter tuple and one coefficient field work across all
losses of at least two. The point and matrix can vary freely. -/
def RationalLossWitnesses : Prop :=
  ∀ x, W.highOrbitLoss x → ∀ σ : ℂ ≃+* ℂ, (∀ c : ℂ, c ∈ K → σ c = c) →
    ∃ (y : C.X) (E : Mat r), σ ∘ f x = f y ∧ E.det ≠ 0 ∧
      (∀ p, step W.label (E * (W.H x x).map σ) p = step W.label (W.H y y) p) ∧
      RationalSpace (carried E (W.pointLieSpace x))

namespace RationalLossWitnesses

variable {W K f} (h : W.RationalLossWitnesses (C := C) K f) {x : C.X}
include h

theorem conjugate (hx : W.highOrbitLoss x) (σ : ℂ ≃+* ℂ) (hs : ∀ c : ℂ, c ∈ K → σ c = c) :
    ∃ y, σ ∘ f x = f y ∧ W.highOrbitLoss y := by
  obtain ⟨y, E, he, ht, hF, hR⟩ := h x hx σ hs
  have hr := pointRank_le_of_carried (B := C) ht hF hR
  refine ⟨y, he, ?_⟩
  rw [highOrbitLoss, W.domain_point] at hx ⊢
  omega

variable [FiniteDimensional ℚ K] (hd : sdim (whole C.X) ≤ 1)
include hd

theorem algebraic (hx : W.highOrbitLoss x) (i : Fin d) : IsAlgebraic ℚ (f x i) := by
  apply W.algebraic_of_curve_drops (A := C) hd (fun u => f u i)
  intro σ
  have hs (c : ℂ) (hc : c ∈ K) : σ c = c :=
    σ.fix ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (⟨c, hc⟩ : K)).algHom K.val)
  obtain ⟨y, he, hy⟩ := h.conjugate hx σ.toRingEquiv hs
  rw [highOrbitLoss, W.domain_point] at hy
  exact ⟨y, mem_univ _, (congrFun he i).symm, by omega⟩

/-- Under the indicated rank comparison, finiteness is equivalent to
bounding the least certificate denominator by a polynomial in the
degree of the whole tuple. The parameter map need not be injective. -/
theorem finiteOptima_iff :
    W.FiniteOptima ↔ ∃ A k : ℕ, ∀ x, W.highOrbitLoss x → (∀ i, IsAlgebraic ℚ (f x i)) →
      W.lossCost x ≤ A * (finrank ℚ (IntermediateField.adjoin ℚ (range (f x))))^k := by
  classical
  constructor
  · intro hw
    have hs : W.exceptionalPoints.Finite := by
      apply (W.exceptionalPoints_iff_optima_curve C.smooth hd).mpr
      rw [←show inside (univ : Set C.X) = univ by ext; simp [inside]]
      exact hw _ isClosed_univ
    obtain ⟨A, hA⟩ := (hs.image W.lossCost).bddAbove
    refine ⟨A, 0, fun x hx _ => ?_⟩
    rw [pow_zero, mul_one]
    rw [highOrbitLoss, W.domain_point] at hx
    exact hA ⟨x, hx, rfl⟩
  rintro ⟨A, k, hb⟩
  apply ConjugateCount.finiteOptima_of_samples (B := C) W hd (A * (finrank ℚ K)^k) k
  intro x hx
  obtain ⟨D, hxD, hcard, hD⟩ := tuple_orbit_over_field K (h.algebraic hd hx)
  have hr (u : D) : ∃ y, f y = u.val ∧ W.highOrbitLoss y := by
    obtain ⟨σ, hs, he⟩ := (hD _).mp u.property
    obtain ⟨y, hy, ht⟩ := h.conjugate hx σ hs
    exact ⟨y, hy.symm.trans he, ht⟩
  choose g he hg using hr
  let E := insert x (Finset.univ.image g)
  have hsub : D ⊆ E.image f := by
    intro u hu
    let v : D := ⟨u, hu⟩
    exact Finset.mem_image.mpr ⟨g v, Finset.mem_insert_of_mem (Finset.mem_image_of_mem g (Finset.mem_univ v)), he v⟩
  have hc : D.card ≤ E.card := (Finset.card_le_card hsub).trans Finset.card_image_le
  refine ⟨E, Finset.mem_insert_self .., fun y hy => ?_⟩
  have ht : f y ∈ D ∧ W.highOrbitLoss y := by
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ⟨hxD, hx⟩
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨(he u).symm ▸ u.property, hg u⟩
  obtain ⟨σ, _, hσ⟩ := (hD _).mp ht.1
  refine ⟨ht.2, (hb y ht.2 (h.algebraic hd ht.2)).trans ?_⟩
  rw [←hσ, tuple_degree_conjugate, mul_assoc, ←mul_pow, mul_comm (finrank ℚ K)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hcard.trans (Nat.mul_le_mul_right _ hc)) _)

end RationalLossWitnesses
end
end ZilberPink.Coordinates.Variation

/-!
## Arithmetic comparison on a curve mapping into a principal open

The image must be stable over the chosen number field. Only the
point Lie spaces at losses of at least two have to be tested in
the Betti markings. The change of frame itself can be transcendental.
-/

namespace ZilberPink.Coordinates.Descent.ZariskiPresentation
open AffinePrincipal GradingProjector
noncomputable section
variable {d r : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0} {V : Variation (obj p hp).M r}
    {J : PlaneVariation.Operation r} (T : ZariskiPresentation (hp := hp) V J)
    {C : ModelObj} {f : C.X → (obj p hp).X} (hf : C.M.RegularInCharts (obj p hp).M f)
    (K : IntermediateField ℚ ℂ)

/-- On each conjugate fiber one only has to test rationality of
the comparison image in its native marking. -/
theorem witnesses
    (hK : ∀ σ : ℂ ≃+* ℂ, (∀ c : ℂ, c ∈ K → σ c = c) → T.Fixed σ)
    (hy : ∀ x, (V.pullback hf).highOrbitLoss (B := C) x → ∀ σ : ℂ ≃+* ℂ,
      (∀ c : ℂ, c ∈ K → σ c = c) → ∃ y, σ ∘ coord (f x) = coord (f y) ∧
        RationalSpace (carried (T.transport (f x) (f y) σ) (V.pointLieSpace (f x)))) :
    (V.pullback hf).RationalLossWitnesses (C := C) K (fun x => coord (f x)) := by
  intro x hx σ hs
  obtain ⟨y, he, hr⟩ := hy x hx σ hs
  exact ⟨y, T.transport (f x) (f y) σ, he, T.transport_det (hK σ hs) he,
    T.transport_flags (hK σ hs) he, hr⟩

end
end ZilberPink.Coordinates.Descent.ZariskiPresentation

namespace ZilberPink.Coordinates.BKU
open DomainQuotient
noncomputable section
variable {C : ModelObj} {r d : ℕ} {V : Variation C.M r} {f : C.X → Vec d}
    {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K]

/-- Rational comparison and a polynomial bound at the algebraic
parameter values suffice for both period-image tests on a curve. -/
theorem curve_of_rational_comparison (hd : sdim (whole C.X) ≤ 1)
    (h : V.RationalLossWitnesses (C := C) K f)
    (hb : ∃ a k : ℕ, ∀ x, V.highOrbitLoss (B := C) x → (∀ i, IsAlgebraic ℚ (f x i)) →
      V.lossCost (B := C) x ≤ a * (Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range (f x))))^k)
    {z : C.X} {Γ : Subgroup (RationalChange r)}
    (hg : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel C.smooth z Γ)
    (hp : IsProperMap (V.hodgePeriodMap hg C.smooth)) :
    FiniteLocus (atypical V hg) ∧ ZilberPink.locus (atypical V hg) ≠ Set.univ := by
  rw [atypical_eq V hg C.smooth hl hp, V.atypicalBySheaf_eq, V.atypicalByDimension_eq C.smooth hg hl]
  exact (V.domainConclusion_of_finiteOptima C.smooth hg (V.domainGeometry C.smooth hg hl)
    ((h.finiteOptima_iff hd).mpr hb)).2

end
end ZilberPink.Coordinates.BKU
