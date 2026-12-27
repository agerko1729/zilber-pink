import ZilberPink.TernaryDescent.Frozen
import ZilberPink.BelyiCurves
import ZilberPink.TernaryDescent.Tests

/-!
# An absolute-degree criterion at an algebraic frozen point

On an arithmetic punctured line with full ternary monodromy contribution,
an external comparison over one number field applies before choosing the
frozen point. At an algebraic choice, all high losses are algebraic. The
polynomial denominator estimate is still a hypothesis.
-/

namespace ZilberPink.Coordinates.Descent
open AffinePrincipal SpinProduct ConjugateCount Set
noncomputable section

variable {d r : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}
  {V : Variation (obj p hp).M r}

/-- One number field controls comparisons simultaneously for every
pair of arguments. The automorphism must also fix the frozen coordinate. -/
theorem frozen_number_field (ha : PrimeChart.ArithmeticProjection.Algebraic p)
    (h : FullTernary (A := obj p hp) V) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧
      ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ K, σ c = c) → ∀ u : part p, (∀ i, σ (coord u i) = coord u i) →
        ∀ x : part p, ∃ y, σ ∘ coord x = coord y ∧
          (V.frozenPair u).pointOrbitRank x = (V.frozenPair u).pointOrbitRank y := by
  let A := (obj p hp).product (obj p hp)
  let H := productIso p p hp hp
  let W := (V.productSum V rfl).pullback H.inverse
  obtain ⟨z, D, ht, hm⟩ := (h.external h rfl).pull_iso H
  have hb := SpinSweep.algebraic_product ha ha
  obtain ⟨T, hT⟩ := zariski_rational_of_ternary D hb ht
  obtain ⟨K, hK, hc⟩ := hT.number_field_comparisons hb
  refine ⟨K, hK, fun σ hσ u hu x => ?_⟩
  let e : A.X := ⟨x, u⟩
  obtain ⟨v, _, he, _⟩ := hc σ hσ (H.map e)
  let e' := H.map.symm v
  have he' : σ ∘ coord (H.map e) = coord (H.map e') := by rwa [H.map.apply_symm_apply]
  have hf := he'
  change σ ∘ vec _ (join p p e) = vec _ (join p p e') at hf
  rw [vec_join, vec_join] at hf
  change σ ∘ Fin.append (coord x) (coord u) = Fin.append (coord e'.fst) (coord e'.snd) at hf
  have hx : σ ∘ coord x = coord e'.fst := by
    funext i
    simpa only [Function.comp_apply, Fin.append_left] using congrFun hf (Fin.castAdd d i)
  have hy : e'.snd = u := by
    apply vec_injective p
    change coord e'.snd = coord u
    funext i
    simpa only [Function.comp_apply, Fin.append_right, hu] using (congrFun hf (Fin.natAdd d i)).symm
  have hh (a : A.X) : D.moving.variation.pointOrbitRank (H.map a) =
      (V.frozenPair a.snd).pointOrbitRank a.fst := by
    have hq := congrFun (hm.moving_orbit D) (ZilberPink.point (H.map a))
    rw [Variation.domain_point, Variation.domain_point] at hq
    change _ = W.pointOrbitRank (H.map a) at hq
    unfold W at hq
    rw [Variation.pullback_pointOrbitRank, H.map.symm_apply_apply] at hq
    exact hq
  have hr := (hh e).symm.trans ((hc.rank_eq hσ he').trans (hh e'))
  rw [hy] at hr
  exact ⟨e'.fst, hx, hr⟩

private theorem point_iff_coords (ha : PrimeChart.ArithmeticProjection.Algebraic p) (hp : p ≠ 0)
    (x : part p) : (model p).AlgebraicPoint x ↔ ∀ i, IsAlgebraic ℚ (coord x i) := by
  refine ⟨fun hx i => (stable p ha hp).chart_algebraic hx (nonzero p x) i.succ, fun hx => ?_⟩
  apply (model p).algebraicPoint_of_chart (nonzero p x)
  intro j
  refine Fin.cases ?_ hx j
  rw [ProjectiveModel.chart, div_self (nonzero p x)]
  exact isAlgebraic_one

private theorem degree_le_relative (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    {v : Vec d} (hv : ∀ i, IsAlgebraic ℚ (v i)) (hr : ∀ i, IsAlgebraic K (v i)) :
    coordinateDegree v ≤ Module.finrank ℚ K * relativeDegree K v := by
  obtain ⟨E, _, h, hE⟩ := tuple_orbit_over_field K hv
  have he : (E : Set (Vec d)) = relativeOrbit K v := Set.ext hE
  rw [← ncard_relativeOrbit hr, ← he, ncard_coe_finset, mul_comm]
  exact h

variable {p : PrimeChart.Pol 1} {hp : p ≠ 0} {V : Variation (obj p hp).M r}

theorem arithmetic_frozen_criterion (ha : PrimeChart.ArithmeticProjection.Algebraic p)
    (h : FullTernary (A := obj p hp) V) {c : part p} (hc : (model p).AlgebraicPoint c) :
    (V.frozenPair c).FiniteOptima ↔ ∃ a k : ℕ, ∀ x, (model p).AlgebraicPoint x →
      (V.frozenPair c).highOrbitLoss (B := obj p hp) x →
      (V.frozenPair c).lossCost (B := obj p hp) x ≤ a * coordinateDegree (coord x)^k := by
  let W := V.frozenPair c
  have hd := (dimension p hp).le
  constructor
  · intro hw
    have hf : {x | W.highOrbitLoss (B := obj p hp) x}.Finite := by
      simpa only [Variation.highOrbitLoss, Variation.domain_point] using
        (W.finiteOptima_iff_loss_two (B := obj p hp) hd).mp hw
    obtain ⟨a, ha⟩ := (hf.image (W.lossCost (B := obj p hp))).bddAbove
    exact ⟨a,0, fun x _ hx => by simpa only [pow_zero, mul_one] using ha ⟨x, hx, rfl⟩⟩
  rintro ⟨a, k, hb⟩
  obtain ⟨K, hK, ht⟩ := frozen_number_field ha h
  letI := hK
  let F := IntermediateField.adjoin ℚ (range (coord c))
  letI := (finite_range (coord c)).to_subtype
  letI : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin
    (by rintro _ ⟨i, rfl⟩; exact ((point_iff_coords ha hp c).mp hc i).isIntegral)
  let L := K ⊔ F
  have hg : W.LossConjugates (C := obj p hp) L coord := by
    intro x hx σ hσ
    obtain ⟨y, hy, he⟩ := ht σ (fun u hu => hσ u ((show K ≤ L from le_sup_left) hu)) c
      (fun i => hσ _ ((show F ≤ L from le_sup_right) (IntermediateField.subset_adjoin _ _ (mem_range_self i)))) x
    refine ⟨y, hy, ?_⟩
    rw [Variation.highOrbitLoss, Variation.domain_point] at hx ⊢
    change W.pointOrbitRank x = W.pointOrbitRank y at he
    rwa [←he]
  apply (hg.finiteOptima_iff_relative hd).mpr
  refine ⟨a * (Module.finrank ℚ L)^k, k, fun x hx => ?_⟩
  have hr := hg.algebraic_over hd hx
  have hu (i) : IsAlgebraic ℚ (coord x i) := (hr i).restrictScalars ℚ
  refine (hb x ((point_iff_coords ha hp x).mpr hu) hx).trans ?_
  rw [mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (degree_le_relative L hu hr) k)

end
end ZilberPink.Coordinates.Descent

/-!
## One arithmetic test on the thrice-punctured sphere

The coefficients of the polynomial bound may depend on the variation
and the algebraic frozen point. Only algebraic test points enter.
-/

namespace ZilberPink.Coordinates.SpinProduct
open Set AffinePrincipal Descent ConjugateCount
noncomputable section

def AlgebraicFrozenOptima (A : ModelObj) : Prop :=
  ∀ (r : ℕ) (V : Variation A.M r), V.weight = 0 → FullTernary (A := A) V →
    ∀ c, A.M.AlgebraicPoint c → (V.frozenPair c).FiniteOptima

private theorem transfer {A B : ModelObj} (F : A.RegularIso B)
    (hF : ∀ x, A.M.AlgebraicPoint x → B.M.AlgebraicPoint (F.map x))
    (h : AlgebraicFrozenOptima B) : AlgebraicFrozenOptima A := by
  intro r V hw hv c hc
  let W := V.pullback F.inverse
  have hf := h r W hw (hv.pull_iso F) (F.map c) (hF c hc)
  refine (V.frozenPair c).finiteOptima_of_matching_ranks (A := A) ?_
    (hf.regular_pullback F.regular B.smooth)
  intro x
  change (V.frozenPair c).pointOrbitRank x =
    (V.frozenPair (F.map.symm (F.map c))).pointOrbitRank (F.map.symm (F.map x))
  rw [F.map.symm_apply_apply, F.map.symm_apply_apply]

def twicePolynomial : PrimeChart.Pol 1 := MvPolynomial.X 0 * (MvPolynomial.X 0 - 1)

theorem twicePolynomial_ne_zero : twicePolynomial ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.eval (fun _ => (2 : ℂ))) h
  norm_num [twicePolynomial] at he

theorem twicePolynomial_algebraic : PrimeChart.ArithmeticProjection.Algebraic twicePolynomial := by
  let q : MvPolynomial (Fin 1) ℚ := MvPolynomial.X 0 * (MvPolynomial.X 0 - 1)
  have he : twicePolynomial = MvPolynomial.map (algebraMap ℚ ℂ) q := by
    simp [twicePolynomial, q]
  intro e
  rw [he, MvPolynomial.coeff_map]
  exact isAlgebraic_algebraMap _

theorem twice_punctures : punctureSet twicePolynomial = {0,1} := by
  ext t
  rw [in_punctureSet _ twicePolynomial_ne_zero]
  simp [twicePolynomial, sub_eq_zero]

local notation "L" => ThreePointOptima.base (punctureSet twicePolynomial)
local notation "D" => obj twicePolynomial twicePolynomial_ne_zero

/-- This estimate at algebraic parameters is open. -/
def ThreePointBound : Prop :=
  ∀ (r : ℕ) (V : Variation (D).M r), V.weight = 0 → FullTernary (A := D) V →
    ∀ c, (D).M.AlgebraicPoint c → ∃ a k : ℕ, ∀ x, (D).M.AlgebraicPoint x →
      (V.frozenPair c).highOrbitLoss (B := D) x →
      (V.frozenPair c).lossCost (B := D) x ≤ a * coordinateDegree (coord x)^k

private theorem exists_iso : ∃ F : (L).RegularIso D,
    (∀ x, (L).M.AlgebraicPoint x ↔ (D).M.AlgebraicPoint (F.map x)) ∧
      ∀ x, coord (F.map x) 0 = AffineLine.coord x := by
  let p := twicePolynomial
  have hp : p ≠ 0 := twicePolynomial_ne_zero
  have hi : Function.Injective (unpunctured p hp) := by
    intro x y he
    apply AffineLine.coord_injective
    rw [←value_unpunctured p hp x, ←value_unpunctured p hp y, he]
  let f : (L).X ≃ (D).X := Equiv.ofBijective (unpunctured p hp) ⟨hi, surjective_unpunctured p hp⟩
  have he (x : (L).X) : (D).M.chart (0 : Fin 2) (f x) = (L).M.chart 0 x := by
    change (model p).chart 0 (unpunctured p hp x) = (AffineLine.model (punctureSet p)).chart 0 x
    rw [unpunctured, chart_into, AffineLine.chart_zero]
    funext i
    fin_cases i <;> rfl
  have hl (x : (L).X) : (L).M.rep x 0 ≠ 0 := by
    change (AffineLine.model (punctureSet p)).rep x 0 ≠ 0
    simp
  have hg : (D).M.RegularInCharts (L).M f.symm := by
    refine fun t => ⟨univ, (0 : Fin 2),0, MvPolynomial.X, fun _ => 1, isOpen_univ, mem_univ _, fun u _ =>
      ⟨nonzero _ _, hl _, fun i => ?_⟩⟩
    simp only [map_one, ne_eq, one_ne_zero, not_false_eq_true, div_one, true_and]
    rw [←he, f.apply_symm_apply]
    exact (MvPolynomial.eval_X _).symm
  have hL : (L).M.StableOverAlgebraics := by
    rw [twice_punctures]
    apply AffineLine.stable_of_algebraic
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact isAlgebraic_zero
    exact isAlgebraic_one
  have hD : (D).M.StableOverAlgebraics := stable _ twicePolynomial_algebraic hp
  refine ⟨⟨f, regular_unpunctured p hp, hg⟩, fun x => ?_, value_unpunctured p hp⟩
  change (L).M.AlgebraicPoint x ↔ (D).M.AlgebraicPoint (f x)
  have hd : (D).M.rep (f x) (0 : Fin 2) ≠ 0 := nonzero _ _
  constructor
  · intro hx
    apply (D).M.algebraicPoint_of_chart hd
    rw [he]
    exact hL.chart_algebraic hx (hl x)
  intro hx
  apply (L).M.algebraicPoint_of_chart (hl x)
  rw [←he]
  exact hD.chart_algebraic hx hd

theorem threePointBound_iff :
    ThreePointBound ↔ AlgebraicFrozenOptima (ThreePointOptima.base {0,1}) := by
  have he : ThreePointBound ↔ AlgebraicFrozenOptima D := by
    constructor
    · exact fun h r V hw hv c hc =>
        (arithmetic_frozen_criterion twicePolynomial_algebraic hv hc).mpr (h r V hw hv c hc)
    exact fun h r V hw hv c hc =>
      (arithmetic_frozen_criterion twicePolynomial_algebraic hv hc).mp (h r V hw hv c hc)
  rw [he, ←twice_punctures]
  obtain ⟨F, hF, _⟩ := exists_iso
  refine ⟨transfer F (fun x => (hF x).mp), transfer F.symm ?_⟩
  intro x hx
  exact (hF (F.map.symm x)).mpr (by rwa [F.map.apply_symm_apply])

end
end ZilberPink.Coordinates.SpinProduct

/-!
## From algebraic frozen points to all curves over the algebraic numbers

Freezing at a nonalgebraic parameter adds only finitely many new
exceptional points. This allows arbitrary fixed fibers in the
reduction to the three-punctured line.
-/

namespace ZilberPink.Coordinates
open Set SpinProduct WeightedVariation
noncomputable section
variable {A B : ModelObj} {r : ℕ} {V : Variation A.M r}

theorem Variation.SquareSites.finite_pair {S : Set A.X} (h : V.SquareSites (A := A) S)
    (hd : sdim (whole A.X) = 1) (hm : V.OrbitFromMonodromy) (hV : V.FiniteOptima)
    {u : A.X} (hu : u ∉ S) : (V.frozenPair u).FiniteOptima := by
  obtain ⟨N, hN⟩ := h.uniform_frozen hd hm
  have hf : {x | V.highOrbitLoss (B := A) x}.Finite := by
    simpa only [highOrbitLoss, domain_point] using (V.finiteOptima_iff_loss_two (B := A) hd.le).mp hV
  apply ((V.frozenPair u).finiteOptima_iff_loss_two (B := A) hd.le).mpr
  refine (hf.union (hN u).1).subset ?_
  intro x hx
  by_cases he : V.highOrbitLoss (B := A) x
  · exact Or.inl he
  refine Or.inr ⟨?_, he, Or.inr hu⟩
  rwa [highOrbitLoss, domain_point]

theorem SpinProduct.FullTernary.finite_all_frozen (h : FullTernary (A := A) V)
    (hd : sdim (whole A.X) = 1) (ha : A.M.StableOverAlgebraics)
    (hf : ∀ u, A.M.AlgebraicPoint u → (V.frozenPair u).FiniteOptima) (u : A.X) :
    (V.frozenPair u).FiniteOptima := by
  by_cases hu : A.M.AlgebraicPoint u
  · exact hf u hu
  have hs := Variation.SquareSites.arithmetic V hd.le ha (h.arithmetic ha)
    ((h.external h rfl).arithmetic (A.M.stableOverAlgebraics_segre A.M ha ha))
  obtain ⟨z, D, _, hm⟩ := h
  apply hs.finite_pair hd hm.orbitFromMonodromy _ hu
  obtain ⟨i, hi⟩ := Segre.exists_nonzero (A.M.nonzero z)
  obtain ⟨x, _, _, _, hx⟩ := ha.exists_algebraicPoint_in_chart A.M.definedOverAlgebraics_univ
    (mem_univ z) hi Filter.univ_mem
  have hq : (V.frozenPair x).LocalHodgeRepresentation V :=
    ((V.pullback (A.M.regular_const A.M x)).directSum_quotient_right V rfl).representation
  exact hq.finiteOptima A.smooth (hf x hx)

namespace ThreePointOptima

private theorem ternary_cover {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)
    (hc : IsCoveringMap hf.onPoints) (hh : ∀ x, (f ⁻¹' {x}).Finite)
    (h : ∀ (s : ℕ) (U : Variation B.M s), U.weight = 0 → FullTernary (A := B) U →
      ∀ x, (U.frozenPair x).FiniteOptima)
    (hv : HasTernaryIdeals (B := A) V) : V.FiniteOptima := by
  obtain ⟨z, D, hD⟩ := hv
  obtain ⟨q, ⟨C⟩⟩ := hf.exists_directImageCharts hc (B.M.point (f z)) (hh (f z))
  let W := C.push D.moving.variation
  obtain ⟨E⟩ := W.exists_monodromySplit_smooth B.smooth (f z)
  have ht := full_moving (C.ternary_push_moving (B := B) D hD E)
  apply FrozenOne.moving_finiteOptima (B := A) V.asWeighted D
  intro u
  let T := pullback hf E.moving.weighted
  have hq := C.quotient_push_moving (A := A) (B := B) D E
  have he : ((E.moving.variation.frozenPair (f u)).pullback hf).LocalHodgeQuotient
      (D.moving.variation.frozenPair u) :=
    quotient_plus (W := T) (W' := D.moving.weighted)
      (quotient_freeze (V := T) (U := D.moving.weighted) hq u) hq
  exact he.representation.finiteOptima A.smooth ((h _ _ rfl ht (f u)).regular_pullback hf B.smooth)

abbrev ArithmeticFrozen : Prop := SpinProduct.AlgebraicFrozenOptima (base {0,1})

theorem ArithmeticFrozen.on_line (h : ArithmeticFrozen) {P : Finset ℂ}
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) {V : Variation (base P).M r}
    (hv : HasTernaryIdeals (B := base P) V) : V.FiniteOptima := by
  obtain ⟨Q, hQ, _, ⟨C⟩⟩ := AffineLine.exists_belyi_cover P hp
  let hf := AffineLine.inclusion_regular hQ
  apply ProjectiveModel.RegularInCharts.finiteOptima_of_cofinite_curve (A := base Q) (B := base P) hf
    (fun x => (finite_singleton x).preimage (AffineLine.inclusion_injective hQ).injOn) V
    (AffineLine.sdim_whole P).le (AffineLine.inclusion_cofinite hQ)
  have hB : (base {0,1}).M.StableOverAlgebraics := Legendre.Factors.stable_line
  exact ternary_cover (A := base Q) (B := base {0,1}) C.regular C.cover C.finite
    (fun s U hw ht => ht.finite_all_frozen (AffineLine.sdim_whole _) hB (h s U hw ht))
    (hv.pullback (B := base Q) hf) _ isClosed_univ

theorem ArithmeticFrozen.period_one (h : ArithmeticFrozen) (ha : A.M.StableOverAlgebraics)
    (hv : HasTernaryIdeals (B := A) V) (hp : V.data.p (whole A.X) ≤ 1) : V.FiniteOptima := by
  by_cases hz : V.data.p (whole A.X) = 0
  · apply V.finiteOptima_of_orbitSpread
    intro x _ y _
    have he := V.pointOrbitRank_eq_of_chosen (z := x) le_rfl
      (V.chosenPeriodMap_constant_on le_rfl A.smooth hz (mem_univ x) (mem_univ y))
    omega
  have hp' : 0 ≤ V.data.p (whole A.X) := Int.natCast_nonneg _
  have hr : V.data.p (whole A.X) = 1 := by omega
  obtain ⟨G, hG⟩ := ha.exists_surjective_curve A.smooth
  have hn : (V.pullback G.regular).data.p (whole G.C.X) ≠ 0 := by
    rw [V.pullback_period G.regular A.smooth, V.period_surjectiveCurve_full A.smooth G hp]
    exact hz
  apply (V.finiteOptima_iff_nonconstant_one A.smooth hr G.regular hn G.C.smooth).mpr
  apply ternary_cover (A := G.C) (B := base _) G.proj.regular G.proj.cover G.proj.finite _
    (hv.pullback G.regular)
  rintro s U _ ⟨z, D, ht, _⟩ x
  have he : HasTernaryIdeals (B := base _) U := ⟨z, D, ht⟩
  exact h.on_line hG.proj.punctures
    ((he.external he rfl).pullback ((base _).M.regular_id.segreMk ((base _).M.regular_const (base _).M x)))

end ThreePointOptima

namespace SpinProduct

/-- The bound for a single base is equivalent to optimal finiteness
on all arithmetic curves with rational ternary monodromy ideals.
The systems on the curves may have any pure weight and fixed part. -/
theorem threePointBound_iff_arithmetic_curves :
    ThreePointBound ↔ ∀ (A : ModelObj), A.M.StableOverAlgebraics → sdim (whole A.X) = 1 →
      ∀ (r : ℕ) (V : Variation A.M r), HasTernaryIdeals (B := A) V → V.FiniteOptima := by
  rw [threePointBound_iff]
  constructor
  · intro h A ha hd r V hv
    exact ThreePointOptima.ArithmeticFrozen.period_one h ha hv ((V.period_le_sdim _).trans hd.le)
  rintro h r V _ ⟨z, D, ht, _⟩ u _
  let L := ThreePointOptima.base {0,1}
  have he : HasTernaryIdeals (B := L) V := ⟨z, D, ht⟩
  exact h L Legendre.Factors.stable_line (AffineLine.sdim_whole _) _ (V.frozenPair u)
    ((he.external he rfl).pullback (L.M.regular_id.segreMk (L.M.regular_const L.M u)))

/-- The source dimension can be arbitrarily large if the period
dimension is at most one. The three-point estimate remains open. -/
theorem threePointBound_iff_period_one :
    ThreePointBound ↔ ∀ (A : ModelObj), A.M.StableOverAlgebraics →
      ∀ (r : ℕ) (V : Variation A.M r), HasTernaryIdeals (B := A) V →
        V.data.p (whole A.X) ≤ 1 → V.FiniteOptima := by
  constructor
  · exact fun h _ ha _ _ hv hp =>
      ThreePointOptima.ArithmeticFrozen.period_one (threePointBound_iff.mp h) ha hv hp
  exact fun h => threePointBound_iff_arithmetic_curves.mpr fun A ha hd r V hv =>
    h A ha r V hv ((V.period_le_sdim _).trans hd.le)

end SpinProduct
end
end ZilberPink.Coordinates

/-!
## Proper period maps in period dimension at most one

The converse tests closed period embeddings on an arithmetic
punctured line. We use the assertion for all domain levels.
-/

namespace ZilberPink.Coordinates.SpinProduct
open Set RankOneProducts AffinePrincipal
noncomputable section

/-- Each direction concerns the universal assertion for the indicated
class of variations. The left side remains unproved in general. -/
theorem threePointBound_iff_proper :
    ThreePointBound ↔ ∀ (A : ModelObj), A.M.StableOverAlgebraics →
      ∀ (r : ℕ) (V : Variation A.M r), HasTernaryIdeals (B := A) V →
        V.data.p (whole A.X) ≤ 1 → ∀ (z : A.X) (Γ : Subgroup (RationalChange r))
          (hg : V.monodromyGroup z ≤ Γ), V.DomainLevel A.smooth z Γ →
            IsProperMap (V.hodgePeriodMap hg A.smooth) →
              FiniteLocus (BKU.atypical V hg) ∧ ZilberPink.locus (BKU.atypical V hg) ≠ univ := by
  constructor
  · intro h A ha r V hv hd z Γ hg hl hp
    have hf := threePointBound_iff_period_one.mp h A ha r V hv hd
    rw [BKU.atypical_eq V hg A.smooth hl hp, V.atypicalBySheaf_eq, V.atypicalByDimension_eq A.smooth hg hl]
    exact (V.domainConclusion_of_finiteOptima A.smooth hg (V.domainGeometry A.smooth hg hl) hf).2
  intro h
  have ht := frozen_of_proper twicePolynomial_ne_zero twicePolynomial_algebraic (by
    intro A ha hd r V hv
    exact h A ha r V hv ((V.period_le_sdim _).trans hd.le))
  intro r V hw hv c hc
  let A := obj twicePolynomial twicePolynomial_ne_zero
  have hV : HasTernaryIdeals (B := A) V := by
    obtain ⟨z, D, hD, _⟩ := hv
    exact ⟨z, D, hD⟩
  have hW : HasTernaryIdeals (B := A) (V.frozenPair c) :=
    (hV.external hV rfl).pullback (B := A) (A.M.regular_id.segreMk (A.M.regular_const A.M c))
  have ho := (Variation.ternary_finiteOptima_iff_arithmeticPoints
    (dimension _ _) (stable _ twicePolynomial_algebraic _) hW).mpr (ht r V hw hv c hc)
  exact (Descent.arithmetic_frozen_criterion twicePolynomial_algebraic hv hc).mp ho

end
end ZilberPink.Coordinates.SpinProduct
