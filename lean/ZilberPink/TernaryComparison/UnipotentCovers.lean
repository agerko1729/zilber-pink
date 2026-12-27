import ZilberPink.TernaryComparison.Denominators
import ZilberPink.TernaryComparison.Meridians
import ZilberPink.TernaryDescent.Isotropic

/-!
# Finiteness after a surjection from a punctured line

For rational ternary ideals it suffices that the moving adjoint have
unipotent generators after pullback. Two explicit substitutions give
the local tests in `BKU.ternary_meridian_powers`.
-/

/-! ## A rational substitution for two finite places -/

namespace ZilberPink.Coordinates.SquaredLine
open AffineLine Set Filter Function PathCover RiemannCover Inertia
open scoped Topology
noncomputable section

variable (T : Finset ℂ) (b c : ℂ)

def value (z : ℂ) := b + (c-b) * t z

private def equation (y : ℂ) : Polynomial ℂ :=
  (Polynomial.X^2+1)^2 - Polynomial.C y * (2*Polynomial.X)^2

private theorem mem_roots {z : ℂ} (hz : z ≠ 0) (y : ℂ) :
    z ∈ (equation y).roots.toFinset ↔ t z = y := by
  have hp : equation y ≠ 0 := by
    intro h
    have hh := congrArg (Polynomial.eval 0) h
    simp [equation] at hh
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hp, ratio _ hz, div_pow,
    div_eq_iff (pow_ne_zero _ (mul_ne_zero two_ne_zero hz))]
  simp [Polynomial.IsRoot, equation, sub_eq_zero]

def removed : Finset ℂ := insert 0 (T.biUnion (fun y => (equation ((y-b)/(c-b))).roots.toFinset))

theorem zero_removed : 0 ∈ removed T b c := Finset.mem_insert_self _ _

variable {T b c}
theorem removed_iff (h : b ≠ c) {z : ℂ} (hz : z ≠ 0) :
    z ∈ removed T b c ↔ value b c z ∈ T := by
  have hc := sub_ne_zero.mpr h.symm
  have he (y) : t z = (y-b)/(c-b) ↔ value b c z = y := by
    rw [eq_div_iff hc, eq_sub_iff_add_eq, mul_comm, add_comm]
    rfl
  simp only [removed, Finset.mem_insert, hz, false_or, Finset.mem_biUnion, mem_roots hz, he]
  simp

theorem cover_nonzero (x : Space (removed T b c)) : coord x ≠ 0 :=
  fun h => coord_notMem x (h.symm ▸ zero_removed T b c)

def cover (T : Finset ℂ) (h : b ≠ c) (x : Space (removed T b c)) : Space T :=
  of (value b c (coord x)) (mt (removed_iff h (cover_nonzero x)).mpr (coord_notMem x))

@[simp] theorem coord_cover (h : b ≠ c) (x : Space (removed T b c)) :
    coord (cover T h x) = value b c (coord x) := rfl

theorem cover_regular (T : Finset ℂ) (h : b ≠ c) :
    (model (removed T b c)).RegularInCharts (model T) (cover T h) := by
  intro x
  let X : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 1
  let N := MvPolynomial.C b*(2*X)^2 + MvPolynomial.C (c-b)*(X^2+1)^2
  refine ⟨univ, 0, 0, ![1, N], ![1, (2*X)^2], isOpen_univ, mem_univ _, fun y _ => ?_⟩
  refine ⟨one_ne_zero, one_ne_zero, fun j => ?_⟩
  fin_cases j
  · simp
  have hy := cover_nonzero y
  simp [X, N, value, hy, ratio _ hy, div_pow]
  field_simp

theorem cover_surjective (hb : b ∈ T) (hc : c ∈ T) (h : b ≠ c) : Surjective (cover T h) := by
  intro y
  let a := (coord y - b)/(c-b)
  have hn := sub_ne_zero.mpr h.symm
  have ha : b + (c-b)*a = coord y := by unfold a; field_simp; ring
  have hy : a ∉ ({0, 1} : Finset ℂ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · simp [h] at ha
      exact coord_notMem y (ha ▸ hb)
    · simp [h] at ha
      exact coord_notMem y (ha ▸ hc)
  obtain ⟨u, hu⟩ := surjective (of a hy)
  have he : value b c (coord u) = coord y := by
    rw [value, ←coord_f, hu]
    exact ha
  let v := of (coord u) (mt (removed_iff h (nonzero u)).mp (he.symm ▸ coord_notMem y))
  exact ⟨v, coord_injective he⟩

end
end ZilberPink.Coordinates.SquaredLine

/-! ## Local exponents of the map branched over two finite places -/

namespace ZilberPink.Coordinates.SquaredLine
open AffineLine Set Filter Function PathCover RiemannCover Inertia
open scoped Topology
noncomputable section

variable (T : Finset ℂ) (b c : ℂ)

def exponent (y : ℂ) : ℕ := if y = b ∨ y = c then 2 else 1

theorem exponent_pos (y : ℂ) : 0 < exponent b c y := by unfold exponent; split <;> decide

private theorem local_degree_two {p : ℂ} (hp : p ∈ P) (hn : p ≠ 0) :
    ∃ u : ℂ → ℂ, ContinuousAt u p ∧ u p ≠ 0 ∧
      ∀ z ≠ 0, t z = t p + (z-p)^2 * u z := by
  have he : p^4 = 1 := by
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact (hn rfl).elim
    · norm_num
    · norm_num
    · rw [show (4 : ℕ) = 2*2 from rfl, pow_mul, Complex.I_sq]
      norm_num
    · rw [show (4 : ℕ) = 2*2 from rfl, pow_mul, neg_sq, Complex.I_sq]
      norm_num
  let u : ℂ → ℂ := fun z => ((z+p)/(2*z))^2
  have hu : u p = 1 := by unfold u; field_simp; ring
  refine ⟨u, by unfold u; fun_prop (disch := simp [hn]), by rw [hu]; exact one_ne_zero, fun z hz => ?_⟩
  have hx := hz
  rw [ratio _ hx, ratio _ hn]
  unfold u
  field_simp
  linear_combination (z^2-p^2)*he

private theorem local_degree_one {p : ℂ} (hp : p ∉ P) (hn : p ≠ 0) :
    ∃ u : ℂ → ℂ, ContinuousAt u p ∧ u p ≠ 0 ∧
      ∀ z ≠ 0, t z = t p + (z-p)^1 * u z := by
  have hh := mt (punctures p hn).mp hp
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hh
  have he : p^2*p^2 - 1 ≠ 0 := by
    have h₁ : t p * (t p - 1) = ((p^2*p^2 - 1)/(4*p^2))^2 := by
      rw [ratio _ hn]
      field_simp
      ring
    intro hy
    rw [hy, zero_div, zero_pow (by decide)] at h₁
    exact mul_ne_zero hh.1 (sub_ne_zero.mpr hh.2) h₁
  let u : ℂ → ℂ := fun z => (z+p)*(z^2*p^2 - 1)/(4*z^2*p^2)
  have hu : u p ≠ 0 := by
    unfold u
    rw [← two_mul]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hn) he) (by simp [hn])
  refine ⟨u, by unfold u; fun_prop (disch := simp [hn]), hu, fun z hz => ?_⟩
  rw [ratio _ hz, ratio _ hn]
  unfold u
  field_simp
  ring

variable {b c}
theorem local_exponent (h : b ≠ c) {p : ℂ} (hn : p ≠ 0) :
    ∃ u : ℂ → ℂ, ContinuousAt u p ∧ u p ≠ 0 ∧
      ∀ z ≠ 0, value b c z = value b c p + (z-p)^(exponent b c (value b c p)) * u z := by
  have hd := sub_ne_zero.mpr h.symm
  have he : (value b c p = b ∨ value b c p = c) ↔ p ∈ P := by
    rw [←punctures p hn, Finset.mem_insert, Finset.mem_singleton]
    unfold value
    constructor
    · intro hv
      rcases hv with hv|hv
      · left
        apply (mul_eq_zero.mp (show (c-b)*t p = 0 by linear_combination hv)).resolve_left hd
      right
      apply mul_left_cancel₀ hd
      linear_combination hv
    rintro (hv|hv) <;> simp [hv]
  have hl : ∃ u : ℂ → ℂ, ContinuousAt u p ∧ u p ≠ 0 ∧
      ∀ z ≠ 0, t z = t p + (z-p)^(exponent b c (value b c p)) * u z := by
    by_cases hp : p ∈ P
    · rw [exponent, if_pos (he.mpr hp)]
      exact local_degree_two hp hn
    rw [exponent, if_neg (mt he.mp hp)]
    exact local_degree_one hp hn
  obtain ⟨u, hu, hu', hv⟩ := hl
  refine ⟨fun z => (c-b)*u z, continuousAt_const.mul hu, mul_ne_zero hd hu', fun z hz => ?_⟩
  rw [show value b c z = b + (c-b)*t z from rfl, hv z hz]
  unfold value
  ring

end
end ZilberPink.Coordinates.SquaredLine

/-!
## Unipotent generators after a surjection from a punctured line

Only the moving adjoint needs unipotent generators upstairs. Pull back
before choosing any ternary subsystems. The ideals downstairs need not
be individually invariant and we impose no null-vector condition.
-/

namespace ZilberPink.Fuchsian.SpinSquare.Dimension
open Coordinates WeightedVariation SpinSweep Set
open private preserves_freeze from ZilberPink.TernaryDescent.Isotropic
noncomputable section

variable {A : ModelObj} {r : ℕ} {V : Variation A.M r} {z : A.X}
    {D : V.MonodromySplit A.smooth z} {P : Finset ℂ} {f : AffineLine.Space P → A.X}
    (hf : (AffineLine.model P).RegularInCharts A.M f) (hs : Function.Surjective f)
    {u : AffineLine.Space P}
include hs

/-- Every complex frozen fiber of the moving adjoint is allowed. -/
theorem TernaryIdeals.frozen_of_unipotent_pullback (h : TernaryIdeals (A := A) D)
    (hu : (D.moving.variation.pullback hf).UnipotentGenerators u) (b : A.X) :
    (D.moving.variation.frozenPair b).FiniteOptima := by
  let B := LineProduct.base P
  let W := D.moving.variation
  let T := W.pullback hf
  obtain ⟨_, E, hE, _⟩ := SpinProduct.full_moving h
  obtain ⟨F⟩ := T.exists_monodromySplit_smooth B.smooth u
  have ht := hE.pullback (B := B) hf F
  obtain ⟨L, hL, he⟩ := ht.split_with_fixed (S := B) (W := T.asWeighted) (D := F) (hu.moving F)
  obtain ⟨y, rfl⟩ := hs b
  let U := sum L
  have hc : (sum (U.freeze y :: L)).V.FiniteOptima := by
    apply (Variation.pullbackZilberPink_iff (A := B) _).mp
    apply split_ternary_line
    intro R hR hp
    rcases List.mem_cons.mp hR with rfl | hR
    · rw [ShortPower.period_freeze (A := B) U y] at hp
      exact (lt_irrefl _ hp).elim
    exact hL R hR hp
  have hr := (preserves_freeze he y).plus he
  have hk : (T.frozenPair y).FiniteOptima :=
    hc.shift 0 (fun Y => (hr.orbit Y).trans (add_zero _).symm)
  apply ((W.frozenPair (f y)).finiteOptima_iff_surjective (A := A) (B := B) hf hs).mpr
  exact Variation.finiteOptima_of_matching_ranks (A := B) _ (fun _ => rfl) hk

/-- Single frozen samples account for the original fixed part. -/
theorem TernaryIdeals.finite_of_unipotent_pullback (h : TernaryIdeals (A := A) D)
    (hu : (D.moving.variation.pullback hf).UnipotentGenerators u) : V.FiniteOptima :=
  FrozenOne.moving_finiteOptima (B := A) V.asWeighted D (h.frozen_of_unipotent_pullback hf hs hu)

end
end ZilberPink.Fuchsian.SpinSquare.Dimension

namespace ZilberPink.Coordinates.BKU
open Set Fuchsian.SpinSquare.Dimension
noncomputable section

/-- The actual period image is tested at the original domain level. -/
theorem ternary_of_unipotent_pullback {A : ModelObj} {r : ℕ} (V : Variation A.M r) {z : A.X}
    (D : V.MonodromySplit A.smooth z) (h : TernaryIdeals (A := A) D)
    {P : Finset ℂ} {f : AffineLine.Space P → A.X} (hf : (AffineLine.model P).RegularInCharts A.M f)
    (hs : Function.Surjective f) {u : AffineLine.Space P}
    (hu : (D.moving.variation.pullback hf).UnipotentGenerators u)
    {y : A.X} {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup y ≤ Γ)
    (hl : V.DomainLevel A.smooth y Γ) (hp : IsProperMap (V.hodgePeriodMap hg A.smooth)) :
    FiniteLocus (atypical V hg) ∧ ZilberPink.locus (atypical V hg) ≠ univ := by
  have ho := h.finite_of_unipotent_pullback hf hs hu
  rw [atypical_eq V hg A.smooth hl hp, V.atypicalBySheaf_eq, V.atypicalByDimension_eq A.smooth hg hl]
  exact (V.domainConclusion_of_finiteOptima A.smooth hg (V.domainGeometry A.smooth hg hl) ho).2

end
end ZilberPink.Coordinates.BKU

/-!
## Freezing a fiber before passing to the moving adjoint

Once every frozen sample of the moving factor gives finiteness, one may
combine the original fixed part with any frozen joint fiber. The two
together have period dimension zero.
-/

namespace ZilberPink.Coordinates.FrozenOne

open WeightedVariation SpinSweep
open private preserves_freeze from ZilberPink.TernaryDescent.Isotropic
noncomputable section

variable {A : ModelObj} {w u : ℤ}
    {V : WeightedVariation A.M w} {M C : WeightedVariation A.M u}

theorem frozen_of_preserves (h : Preserves (B := A) V (M.plus C))
    (hp : C.V.data.p (whole A.X) = 0) (hm : ∀ x, (M.V.frozenPair x).FiniteOptima) (b : A.X) :
    (V.V.frozenPair b).FiniteOptima := by
  let F := (M.plus C).freeze b
  have hz : (F.plus C).V.data.p (whole A.X) = 0 := by
    rw [ShortPower.period_plus_fixed (A := A) F C hp]
    exact ShortPower.period_freeze (A := A) (M.plus C) b _
  have hs := finiteOptima (B := A) M (F.plus C) hz hm
  have he : (M.plus (F.plus C)).V.LocalHodgeRepresentation (F.plus (M.plus C)).V :=
    representation_pair ((MovingField.right M (F.plus C)).trans (MovingField.left F C))
      (representation_pair (MovingField.left M (F.plus C))
        ((MovingField.right M (F.plus C)).trans (MovingField.right F C)))
  have hr := (preserves_freeze h b).plus h
  exact (he.finiteOptima A.smooth hs).shift 0 (fun Y => (hr.orbit Y).trans (add_zero _).symm)

theorem frozen_of_moving {r : ℕ} {U : Variation A.M r} {z : A.X} (D : U.MonodromySplit A.smooth z)
    (hm : ∀ x, (D.moving.variation.frozenPair x).FiniteOptima) (b : A.X) :
    (U.frozenPair b).FiniteOptima :=
  frozen_of_preserves (Preserves.joint (B := A) (U := U.asWeighted) D) D.zero hm b

end
end ZilberPink.Coordinates.FrozenOne

namespace ZilberPink.Fuchsian.SpinSquare.Dimension
open Coordinates
noncomputable section

variable {A : ModelObj} {r : ℕ} {V : Variation A.M r} {z : A.X}
    {D : V.MonodromySplit A.smooth z} {P : Finset ℂ} {f : AffineLine.Space P → A.X}

theorem TernaryIdeals.original_frozen_of_unipotent_pullback (h : TernaryIdeals (A := A) D)
    (hf : (AffineLine.model P).RegularInCharts A.M f) (hs : Function.Surjective f)
    {u : AffineLine.Space P} (hu : (D.moving.variation.pullback hf).UnipotentGenerators u) (b : A.X) :
    (V.frozenPair b).FiniteOptima :=
  FrozenOne.frozen_of_moving (A := A) D (h.frozen_of_unipotent_pullback hf hs hu) b

end
end ZilberPink.Fuchsian.SpinSquare.Dimension

/-! ## Local criteria for a surjection with unipotent generators -/

namespace ZilberPink.Coordinates.AffineLine
open RiemannCover Inertia Function Set Filter
open scoped Topology
noncomputable section

variable {T : Finset ℂ} {r : ℕ} (V : Variation (model T) r) (z : Space T)

/-- At the specified puncture one meridian power is unipotent up to scalar. -/
def ProjectiveMeridianPower (p : ℂ) (n : ℕ) : Prop :=
  ∃ (g : (model T).Loops z) (c : ℂ), Meridian (some p) (planeLoops z g) ∧
    c ≠ 0 ∧ IsNilpotent (c • (V.loopChange z g).l ^ n - 1)

/-- Infinity is unrestricted. Among the finite punctures one may be unrestricted,
or two may need squaring. All remaining meridians are projectively unipotent. -/
def MeridianPowerCondition : Prop :=
  (∃ b : ℂ, ∀ p ∈ T, p ≠ b → ProjectiveMeridianPower V z p 1) ∨
  (∃ b ∈ T, ∃ c ∈ T, b ≠ c ∧ ∀ p ∈ T, ProjectiveMeridianPower V z p (SquaredLine.exponent b c p))

variable {V z} (D : V.MonodromySplit (smooth T) z)

/-- In the second case the two poles of the rational substitution are zero and
infinity. A further cyclic substitution takes care of zero. -/
theorem unipotent_pullback_of_meridians (h : MeridianPowerCondition V z) :
    ∃ (S : Finset ℂ) (f : Space S → Space T) (hf : (model S).RegularInCharts (model T) f),
      Surjective f ∧ ∃ y, (D.moving.variation.pullback hf).UnipotentGenerators y := by
  let W := D.moving.variation
  rcases h with ⟨b, h⟩ | ⟨b, hb, c, hc, hbc, h⟩
  · apply exists_unipotent_pullback W b
    intro x p hp hn g hg
    obtain ⟨j, v, hj, hv, hu⟩ := h p hp hn
    simpa only [pow_one] using moving_meridian_projective_power D hj hv hu hg
  let S := SquaredLine.removed T b c
  let f := SquaredLine.cover T hbc
  have hf := SquaredLine.cover_regular T hbc
  have ha (x : Space S) (p : ℂ) (hp : p ∈ S) (hn : p ≠ 0)
      (g : (model S).Loops x) (hg : Meridian (some p) (planeLoops x g)) :
      IsNilpotent (((W.pullback hf).loopChange x g).l - 1) := by
    let q := SquaredLine.value b c p
    obtain ⟨u, h₁, h₂, he⟩ := SquaredLine.local_exponent hbc hn
    have he' (v : ℂ) (hv : v ∉ S) : coord (f (of v hv)) =
        q + (v - p) ^ (SquaredLine.exponent b c q) * u v :=
      he v (SquaredLine.cover_nonzero (of v hv))
    obtain ⟨w, hw, ht⟩ := pullback_meridian W hf (SquaredLine.exponent_pos b c q)
      h₁ h₂ (Eventually.of_forall he') hg
    rw [ht]
    obtain ⟨j, v, hj, hv, hu⟩ := h q ((SquaredLine.removed_iff hbc hn).mp hp)
    exact moving_meridian_projective_power D hj hv hu hw
  obtain ⟨Q, g, hg, hgs, y, hy⟩ := exists_unipotent_pullback (W.pullback hf) 0 ha
  refine ⟨Q, f ∘ g, hf.comp hg, (SquaredLine.cover_surjective hb hc hbc).comp hgs, y, ?_⟩
  rw [W.pullback_comp_eq (T := LineProduct.base T) (B := LineProduct.base S)
    (A := LineProduct.base Q) hf hg (hf.comp hg) rfl] at hy
  exact hy

end
end ZilberPink.Coordinates.AffineLine

namespace ZilberPink.Coordinates
open AffineLine Fuchsian.SpinSquare.Permuted Set
noncomputable section

/-- One integer bound on the projector at every loss of at least two orbit dimensions. -/
def SpinProduct.BoundedProjector {T : Finset ℂ} {r : ℕ} (W : Variation (model T) r) : Prop :=
  ∃ a : ℕ, ∀ x, W.highOrbitLoss (B := LineProduct.base T) x →
    ∃ d : ℤ, d ≠ 0 ∧ FixedSpan.Integral ((d : ℂ) • (W.gradingProjector x).val) ∧ d.natAbs ≤ a

theorem SpinProduct.boundedProjector_of_finiteOptima {T : Finset ℂ} {r : ℕ}
    (W : Variation (model T) r) (h : W.FiniteOptima) : BoundedProjector W := by
  let B := LineProduct.base T
  have ht : {x | W.highOrbitLoss (B := B) x}.Finite := by
    simpa only [Variation.highOrbitLoss, Variation.domain_point] using
      (W.finiteOptima_iff_loss_two (B := B) (sdim_whole T).le).mp h
  obtain ⟨a, ha⟩ := (ht.image (fun x => RationalAdvance.lieDenominator (B := B) W (ZilberPink.point x))).bddAbove
  exact ⟨a, fun x hx => (W.lieDenominator_point_le_iff (A := B) x a).mp (ha ⟨x, hx, rfl⟩)⟩

variable {T : Finset ℂ} {r : ℕ} (V : Variation (model T) r) {z : Space T}
    (D : V.MonodromySplit (smooth T) z) (h : TernaryIdeals D) (hm : MeridianPowerCondition V z)
include h hm

/-- In the local monodromy cases the clearing bound holds with exponent zero.
The constant can depend on the complex mark used for the frozen summand. -/
theorem SpinProduct.frozen_projectors_of_meridians (b : Space T) :
    BoundedProjector (V.frozenPair b) ∧ BoundedProjector (D.moving.variation.frozenPair b) := by
  obtain ⟨S, f, hf, hs, y, hy⟩ := unipotent_pullback_of_meridians D hm
  have ht : Fuchsian.SpinSquare.Dimension.TernaryIdeals (A := LineProduct.base T) D := h
  exact ⟨boundedProjector_of_finiteOptima _ (ht.original_frozen_of_unipotent_pullback hf hs hy b),
    boundedProjector_of_finiteOptima _ (ht.frozen_of_unipotent_pullback hf hs hy b)⟩

/-- No local test at infinity and no bound on the total monodromy dimension. -/
theorem BKU.ternary_meridian_powers {y : Space T} {Γ : Subgroup (RationalChange r)}
    (hg : V.monodromyGroup y ≤ Γ) (hl : V.DomainLevel (smooth T) y Γ)
    (hp : IsProperMap (V.hodgePeriodMap hg (smooth T))) :
    FiniteLocus (BKU.atypical V hg) ∧ ZilberPink.locus (BKU.atypical V hg) ≠ univ := by
  obtain ⟨S, f, hf, hs, u, hu⟩ := unipotent_pullback_of_meridians D hm
  exact ternary_of_unipotent_pullback (A := LineProduct.base T) V D h hf hs hu hg hl hp

end
end ZilberPink.Coordinates
