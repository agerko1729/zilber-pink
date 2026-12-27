import ZilberPink.GlobalCounts.Weights
import ZilberPink.ModelConjugation.Degree
import ZilberPink.ModelConjugation.Dimensions

/-!
# Conjugate orbits and the sum of geometric degrees

For a family with a subpower bound on the sum of degrees, a
polynomial bound on complexity in the sum of degrees of a finite
set forces all such sets into one finite family. We apply this
first to the Lie denominator on complete orbits. The denominator need not be constant on an orbit.
Source optima, period optima and maximal atypical members all have
the required count. At a proper domain level the last family
includes the singular period image clause.
-/

namespace ZilberPink.Coordinates.ModelConjugation
open Set HorizontalDimension LinearDegree RationalAdvance
open private degree_change from ZilberPink.GlobalCounts.Weights
open private OrbitLoss.atypical_families from ZilberPink.Isolation.Projections
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) {D : Set B.X}
local notation "Var" => Subvariety B.X
variable {O : Set (Subvariety B.X)}

/-- The number of conjugates over the chosen coefficients multiplied
by the geometric degree in the given projective model. -/
def totalDegree (B : ModelObj) (S : Finset ℂ) (Y : Subvariety B.X) : ℕ :=
  (orbit B S Y).ncard * degree B Y

theorem totalDegree_eq {S : Finset ℂ} {Y Z : Var} (hz : Z ∈ orbit B S Y) :
    totalDegree B S Z = totalDegree B S Y := by
  unfold totalDegree
  rw [orbit_eq hz]
  obtain ⟨_,_,A,rfl⟩ := hz
  rw [A.degree]

def OrbitBound (O : Set Var) (S : Finset ℂ) : Prop :=
  ∃ a k : ℕ, ∀ Y ∈ O, lieDenominator V Y ≤ a * (1 + totalDegree B S Y)^k

/-- One finitely generated field works for every member. After any
further finite enlargement the equivalence still holds, with new
polynomial constants allowed. -/
def OrbitCriterion (O : Set Var) : Prop :=
  ∃ T : Finset ℂ, ∀ S : Finset ℂ, T ⊆ S →
    (∀ σ, Fix σ S → Nonempty (Action B σ)) ∧
    (∀ Y ∈ O, (orbit B S Y).Finite ∧ orbit B S Y ⊆ O) ∧
    (O.Finite ↔ OrbitBound V O S)

private theorem countable_family (h : DegreeCount B O (lieDenominator V)) : O.Countable := by
  obtain ⟨_,_,hc⟩ := h 1 zero_lt_one
  let F := fun n : ℕ => {Y ∈ O | (lieDenominator V Y : ℝ) ≤ n + 1}
  have hf (n : ℕ) : (F n).Countable := (hc _ (le_add_of_nonneg_left (Nat.cast_nonneg n))).choose.countable
  refine (countable_iUnion hf).mono fun Y hY => mem_iUnion_of_mem (lieDenominator V Y) ?_
  exact ⟨hY,le_add_of_nonneg_right zero_le_one⟩

/-- Count all members of finite sets whose complexity grows at most
polynomially in the sum of their projective degrees. -/
theorem finite_degree_packets {D : Var → ℕ} (hO : DegreeCount B O D) (a k : ℕ) :
    {Y : Var | ∃ E : Finset Var, Y ∈ E ∧ ∀ Z ∈ E,
      Z ∈ O ∧ D Z ≤ a * (1 + E.sum (degree B))^k}.Finite := by
  classical
  let F := fun H : ℝ => {Y ∈ O | (D Y : ℝ) ≤ a * (1+H)^k}
  have hb (H : ℝ) (hH : 1 ≤ H) (Y : Var) (hY : Y ∈ F H) :
      Y ∈ O ∧ (D Y : ℝ) ≤ (a*2^k : ℕ) * H^k := by
    refine ⟨hY.1,hY.2.trans ?_⟩
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc,←mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) (Nat.cast_nonneg _)
  obtain ⟨C,hC,h⟩ := degree_change hO F (a*2^k) k hb (show (0:ℝ) < 1/2 by norm_num)
  let H := max 1 (C^2)
  obtain ⟨hF,_⟩ := h H (le_max_left ..)
  refine hF.subset ?_
  rintro Y ⟨E, hy, hE⟩
  let N := E.sum (degree B)
  have hn : 0 < N := (degree_spec B Y).2.trans_le
    (Finset.single_le_sum (fun Z _ => Nat.zero_le (degree B Z)) hy)
  obtain ⟨hf,hf'⟩ := h N (Nat.one_le_cast.mpr hn)
  have ht : E ⊆ hf.toFinset := by
    intro Z hZ
    obtain ⟨hz, hd⟩ := hE Z hZ
    exact hf.mem_toFinset.mpr ⟨hz, by exact_mod_cast hd⟩
  have hh : (N : ℝ) ≤ C * Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]
    have hle := Finset.sum_le_sum_of_subset (f := degree B) ht
    exact (Nat.cast_le.mpr hle).trans hf'
  have hr : Real.sqrt N ≤ C := by
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
    rwa [Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hN : (N : ℝ) ≤ H := ((Real.sq_sqrt (Nat.cast_nonneg N)).ge.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hr 2)).trans (le_max_right ..)
  obtain ⟨hi, hb⟩ := hf.mem_toFinset.mp (ht hy)
  exact ⟨hi, hb.trans (by gcongr)⟩

/-- Count members whose entire finite orbit belongs to the counted
family and satisfies the bound. No invariance of the family is needed. -/
theorem finite_polynomial_orbits (hO : DegreeCount B O (lieDenominator V)) (S : Finset ℂ) (a k : ℕ) :
    {Y : Var | (orbit B S Y).Finite ∧ orbit B S Y ⊆ O ∧
      ∀ Z ∈ orbit B S Y, lieDenominator V Z ≤ a * (1 + totalDegree B S Y)^k}.Finite := by
  classical
  refine (finite_degree_packets hO a k).subset ?_
  rintro Y ⟨ho, hi, hY⟩
  refine ⟨ho.toFinset, ho.mem_toFinset.mpr (orbit_self S Y), fun Z hz => ?_⟩
  have he : ho.toFinset.sum (degree B) = totalDegree B S Y := by
    rw [totalDegree, ncard_eq_toFinset_card _ ho]
    exact Finset.sum_const_nat (by
      intro W hW
      obtain ⟨_,_,A,rfl⟩ := ho.mem_toFinset.mp hW
      exact A.degree Y)
  rw [he]
  exact ⟨hi (ho.mem_toFinset.mp hz), hY Z (ho.mem_toFinset.mp hz)⟩

private theorem family_test (hO : DegreeCount B O (lieDenominator V)) (S : Finset ℂ)
    (hs : ∀ σ, Fix σ S → Nonempty (Action B σ)) (hi : ∀ Y ∈ O, orbit B S Y ⊆ O) :
    (∀ Y ∈ O, (orbit B S Y).Finite ∧ orbit B S Y ⊆ O) ∧ (O.Finite ↔ OrbitBound V O S) := by
  have hc := countable_family V hO
  have ho (Y : Var) (hY : Y ∈ O) := (orbit_of_countable S hs Y (hc.mono (hi Y hY))).1
  refine ⟨fun Y hY => ⟨ho Y hY,hi Y hY⟩,?_,?_⟩
  · intro hf
    obtain ⟨a,ha⟩ := (hf.image (lieDenominator V)).bddAbove
    exact ⟨a,0,fun Y hY => by simpa using ha (mem_image_of_mem _ hY)⟩
  rintro ⟨a,k,h⟩
  refine (finite_polynomial_orbits V hO S a k).subset fun Y hY => ⟨ho Y hY,hi Y hY,fun Z hz => ?_⟩
  simpa only [totalDegree_eq hz] using h Z (hi Y hY hz)

theorem orbitCriterion (hO : DegreeCount B O (lieDenominator V))
    (h : ∃ T : Finset ℂ, ∀ σ, Fix σ T → ∀ (A : Action B σ) Y, A.var Y ∈ O ↔ Y ∈ O) :
    OrbitCriterion V O := by
  obtain ⟨T,hT⟩ := h
  obtain ⟨R,hR⟩ := parameters_action B
  refine ⟨T ∪ R,fun S hS => ?_⟩
  have hs : ∀ σ, Fix σ S → Nonempty (Action B σ) :=
    fun σ h => hR σ ((h.mono hS).mono Finset.subset_union_right)
  refine ⟨hs,family_test V hO S hs ?_⟩
  rintro Y hY _ ⟨σ,hσ,A,rfl⟩
  exact (hT σ ((hσ.mono hS).mono Finset.subset_union_left) A Y).mpr hY

variable {V}

theorem DomainInvariant.periodDefect (hV : DomainInvariant (B := B) V) : Invariant (B := B) V.data.δ := by
  obtain ⟨S,hS⟩ := hV
  obtain ⟨T,hT⟩ := period_of_monodromy V (invariant_monodromy V)
  exact ⟨S ∪ T,fun σ h A Y => congrArg₂ (· - ·)
    (hS σ (h.mono Finset.subset_union_left) A Y) (hT σ (h.mono Finset.subset_union_right) A Y)⟩

theorem DomainInvariant.optimal_orbits (hV : DomainInvariant (B := B) V) (hD : IsClosed D) :
    OrbitCriterion V (optima V.data.e (inside D)) :=
  orbitCriterion V (degree_optima V hD) (hV.defect.optima hD)

theorem DomainInvariant.period_optimal_orbits (hV : DomainInvariant (B := B) V) (hD : IsClosed D) :
    OrbitCriterion V (optima V.data.δ (inside D)) :=
  orbitCriterion V (degree_period_optima V hD) (hV.periodDefect.optima hD)

variable {σ : ℂ ≃+* ℂ} (A : Action B σ)

theorem Action.special_iff (ha : ∀ Y, V.data.a (A.var Y) = V.data.a Y) (Y : Var) :
    A.var Y ∈ V.data.special ↔ Y ∈ V.data.special := by
  have he (Z : Var) (hz : Y < Z) : V.data.g (A.var Z) = V.data.g (A.var Y) ↔ V.data.g Z = V.data.g Y := by
    rw [eq_comm (a := V.data.g (A.var Z)),eq_comm (a := V.data.g Z),
      ←V.domain_eq_iff_group_eq_smooth B.smooth (A.var.monotone hz.le),
      ←V.domain_eq_iff_group_eq_smooth B.smooth hz.le,ha,ha]
  refine ⟨fun h Z hz heq => h _ (A.var.strictMono hz) ((he Z hz).mpr heq),?_⟩
  intro h Z hz heq
  obtain ⟨U,rfl⟩ := A.var.surjective Z
  exact h U (A.var.lt_iff_lt.mp hz) ((he U (A.var.lt_iff_lt.mp hz)).mp heq)

private theorem maximal_iff (ha : ∀ Y, A.var Y ∈ O ↔ Y ∈ O) (Y : Var) :
    A.var Y ∈ maximalMembers O ↔ Y ∈ maximalMembers O := by
  refine ⟨fun h => ⟨(ha Y).mp h.1,fun Z hz hlt => h.2 _ ((ha Z).mpr hz) (A.var.strictMono hlt)⟩,?_⟩
  intro h
  refine ⟨(ha Y).mpr h.1,fun Z hz hlt => ?_⟩
  obtain ⟨U,rfl⟩ := A.var.surjective Z
  exact h.2 U ((ha U).mp hz) (A.var.lt_iff_lt.mp hlt)

variable {z : B.X} {Γ : Subgroup (RationalChange r)}

/-- The coefficients may depend on the level through the closed
preimage of the singular locus of the full period image. -/
theorem DomainInvariant.maximal_atypical_orbits (hV : DomainInvariant (B := B) V)
    (hg : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel B.smooth z Γ)
    (hp : IsProperMap (V.hodgePeriodMap hg B.smooth)) :
    OrbitCriterion V (maximalMembers (BKU.atypical V hg)) := by
  apply orbitCriterion V (degree_maximal_atypical V hg hl hp)
  rw [OrbitLoss.atypical_families hg hl hp]
  let D := V.chosenPeriodMap hg ⁻¹' V.hodgeSingular hg
  obtain ⟨R,hR⟩ := parameters_closed B (show IsClosed D from (V.domainGeometry B.smooth hg hl).2.1)
  obtain ⟨T,hT⟩ := hV.periodDefect
  obtain ⟨S,hS⟩ := hV
  refine ⟨S ∪ T ∪ R,fun σ hs A => maximal_iff A fun Y => ?_⟩
  have ha := A.special_iff (hS σ (fun c hc => hs c (by simp [hc])) A) Y
  have ht := hT σ (fun c hc => hs c (by simp [hc])) A Y
  have hd : A.var Y ∈ inside D ↔ Y ∈ inside D := by
    change A.e '' (Y : Set B.X) ⊆ D ↔ (Y : Set B.X) ⊆ D
    nth_rw 1 [←hR σ (hs.mono Finset.subset_union_right) A]
    exact image_subset_image_iff A.e.injective
  change (A.var Y ∈ V.data.special ∧ V.data.δ (A.var Y) < V.data.δ _ ∨
    A.var Y ∈ V.data.special ∧ A.var Y ∈ inside D) ↔ _
  rw [ha,ht,hd]
  rfl

variable (V)

/-- The estimate is only tested over one field, which must allow
all the actions and keep every conjugate in the family. -/
def StableOrbitBound (O : Set Var) : Prop :=
  ∃ S : Finset ℂ, (∀ σ, Fix σ S → Nonempty (Action B σ)) ∧
    (∀ Y ∈ O, orbit B S Y ⊆ O) ∧ OrbitBound V O S

theorem finite_iff_stableOrbitBound (hO : DegreeCount B O (lieDenominator V)) :
    O.Finite ↔ StableOrbitBound V O := by
  constructor
  · intro hf
    letI := hf.fintype
    obtain ⟨R,hR⟩ := parameters_all (fun (Y : O) => parameters_closed B Y.val.isClosed)
    obtain ⟨T,hT⟩ := parameters_action B
    let S := R ∪ T
    have hs : ∀ σ, Fix σ S → Nonempty (Action B σ) := fun σ h => hT σ (h.mono Finset.subset_union_right)
    have hi : ∀ Y ∈ O, orbit B S Y ⊆ O := by
      rintro Y hY _ ⟨σ,h,A,rfl⟩
      have he : A.var Y = Y := SetLike.coe_injective (hR σ (h.mono Finset.subset_union_left) ⟨Y,hY⟩ A)
      rwa [he]
    exact ⟨S,hs,hi,(family_test V hO S hs hi).2.mp hf⟩
  rintro ⟨S,hs,hi,hb⟩
  exact (family_test V hO S hs hi).2.mpr hb

theorem maximal_atypical_iff_orbit_bound (hg : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel B.smooth z Γ)
    (hp : IsProperMap (V.hodgePeriodMap hg B.smooth)) :
    (maximalMembers (BKU.atypical V hg)).Finite ↔ StableOrbitBound V (maximalMembers (BKU.atypical V hg)) :=
  finite_iff_stableOrbitBound V (degree_maximal_atypical V hg hl hp)

/-- The universal test keeps the same connected neat levels and
properness assumption as the pure integral conjecture. -/
theorem conjecture_iff_orbit_bound :
    BKU.Conjecture ↔
      ∀ (B : ModelObj) (r : ℕ) (D : StalkVariation B.M r) (z : B.X) (Γ : Subgroup (RationalChange r))
        (hg : D.atlas.monodromyGroup z ≤ Γ), Γ ≤ D.atlas.integralIdentityGroup B.smooth z →
        Γ.relIndex (D.atlas.integralGenericGroup B.smooth z) ≠ 0 → NeatLevel Γ →
        IsProperMap (D.atlas.hodgePeriodMap hg B.smooth) →
        StableOrbitBound D.atlas (maximalMembers (BKU.atypical D.atlas hg)) := by
  constructor <;> intro h B r D z Γ hg hi hf hn hp
  all_goals
    have he := maximal_atypical_iff_orbit_bound D.atlas hg
      (D.atlas.arithmeticLevel_of_connected B.smooth z hi hf).domain hp
    have ht := h B r D z Γ hg hi hf hn hp
  · exact he.mp ht
  exact he.mpr ht

end
end ZilberPink.Coordinates.ModelConjugation
