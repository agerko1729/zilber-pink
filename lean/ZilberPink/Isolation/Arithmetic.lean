import ZilberPink.ModelConjugation.Orbits
import ZilberPink.MovingPeriods.Isolated
import ZilberPink.Isolation.ExcludedPairs
import ZilberPink.Isolation.PairLinks
import ZilberPink.Isolation.OpenInputs

/-!
# Testing the degree estimate on a stable family of optimal points

## Degree of the chart tuple

Only the points in this family must satisfy the polynomial estimate.
It is enough to prove the bound over a cofinal choice of finite sets
of field generators.
-/

namespace ZilberPink.Coordinates.ModelConjugation
open Set Classical RankSections ConjugateCount HorizontalDimension LinearDegree RationalAdvance
noncomputable section
variable {B : ModelObj} {S : Finset ℂ} {x : B.X}
local notation "Var" => Subvariety B.X

theorem degree_chart_le_orbit (hs : ∀ σ, Fix σ S → Nonempty (Action B σ))
    (hf : (orbit B S (point x)).Finite) (j : Fin B.n) :
    0 < relDegree S (B.M.chart j x) ∧
      relDegree S (B.M.chart j x) ≤ (orbit B S (point x)).ncard := by
  let f (Z : Var) := B.M.chart j Z.isIrreducible.1.choose
  have he (z : B.X) : f (point z) = B.M.chart j z :=
    congrArg (B.M.chart j) (mem_singleton_iff.mp (point z).isIrreducible.1.choose_spec)
  have h : tupleOrbit (S : Set ℂ) (B.M.chart j x) ⊆ f '' orbit B S (point x) := by
    rintro _ ⟨σ, hσ, rfl⟩
    obtain ⟨A⟩ := hs σ hσ
    exact ⟨A.var (point x), ⟨σ, hσ, A, rfl⟩, by rw [A.point, he, A.chart]⟩
  have hc := ((hf.image f).subset h).countable
  refine ⟨relDegree_pos_of_countable hc, ?_⟩
  rw [← (relDegree_orbit_of_countable hc).2]
  exact (ncard_le_ncard h (hf.image f)).trans (ncard_image_le hf)

variable {r : ℕ} (V : Variation B.M r) {T : Set B.X}

/-- For each requested field enlargement, one further enlargement
and polynomial must work on the whole family. -/
def DegreeBoundOn (T : Set B.X) : Prop :=
  ∀ R : Finset ℂ, ∃ S : Finset ℂ, R ⊆ S ∧ ∃ a k : ℕ, ∀ x ∈ T, ∀ j, B.M.rep x j ≠ 0 →
    let d := relDegree S (B.M.chart j x)
    0 < d → lieDenominator V (point x) ≤ a * (1 + d)^k

theorem finite_of_degreeBoundOn {Y : Subvariety B.X} (ht : T ⊆ optimalPoints V Y)
    (hi : ∃ R : Finset ℂ, ∀ σ, Fix σ R → ∀ A : Action B σ, ∀ x ∈ T, A.e x ∈ T)
    (hb : DegreeBoundOn V T) : T.Finite := by
  obtain ⟨R, hR⟩ := hi
  obtain ⟨P, hP⟩ := parameters_action B
  obtain ⟨S, hS, a, k, hc⟩ := hb (R ∪ P)
  have hs : ∀ σ, Fix σ S → Nonempty (Action B σ) :=
    fun σ hσ => hP σ ((hσ.mono hS).mono Finset.subset_union_right)
  have ho (x : B.X) (hx : x ∈ T) : orbit B S (point x) ⊆ point '' T := by
    rintro _ ⟨σ, hσ, A, rfl⟩
    rw [A.point]
    exact mem_image_of_mem _ (hR σ ((hσ.mono hS).mono Finset.subset_union_left) A x hx)
  have hopt : point '' T ⊆ optima V.data.e (inside (Y : Set B.X)) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ht hx
  have hct := (countable_relative V Y).mono (fun _ hz => relative_of_optimal (hopt hz))
  have hf (x : B.X) (hx : x ∈ T) := (orbit_of_countable S hs (point x) (hct.mono (ho x hx))).1
  have inj : Function.Injective (point : B.X → Var) :=
    fun _ _ he => singleton_injective (congrArg (fun Z : Var => (Z : Set B.X)) he)
  refine ((finite_polynomial_orbits V (degree_optima V Y.isClosed) S a k).preimage inj.injOn).subset ?_
  intro x hx
  refine ⟨hf x hx, (ho x hx).trans hopt, ?_⟩
  intro Z hZ
  obtain ⟨y, hy, rfl⟩ := ho x hx hZ
  obtain ⟨j, hj⟩ := Segre.exists_nonzero (B.M.nonzero y)
  obtain ⟨hd, he⟩ := degree_chart_le_orbit hs (hf y hy) j
  rw [← totalDegree_eq hZ]
  have hu : relDegree S (B.M.chart j y) ≤ totalDegree B S (point y) :=
    he.trans (Nat.le_mul_of_pos_right _ (degree_spec B (point y)).2)
  exact (hc y hy j hj hd).trans (by gcongr)

end
end ZilberPink.Coordinates.ModelConjugation

/-!
## The arithmetic tests after removing transported pairwise losses

The degree bound applies only to points satisfying both geometric
restrictions. The rank test concerns the same sublist before and
after conjugation. It allows growth strictly smaller than the
original excess, and is unnecessary on invariant sublists.
-/

namespace ZilberPink.Coordinates.OrbitLoss
open Set Classical RankSections IrreducibleFactors ModelConjugation WeightedVariation
noncomputable section
variable {B : ModelObj} {z : B.X}
local notation "W" => WeightedVariation B.M 0
local notation "E" => whole B.X

def testedPoints (H : Finset W) (Y : Subvariety B.X) (T : Set B.X) : Set B.X :=
  {x ∈ T | x ∉ exceptionalMatches (B := B) H Y ∧ ∀ U ∈ H, U.V.PeriodCodimAt (B := B) x (U.V.data.p Y)}

/-- The possible gain on the sublist must be large enough to
erase the strict defect drop for the rank test to be needed. -/
def RemainingGain (H : Finset W) (Y : Subvariety B.X) (T : Set B.X) : Prop :=
  ∃ S : Finset ℂ, ∀ σ, Fix σ S → ∀ (A : Action B σ) (x : B.X), x ∈ T → A.e x ∈ (Y : Set B.X) →
    let V := (sum (remainingFactors (B := B) H Y x).toList).V
    let b := (sum H.toList).V.data.e Y - (sum H.toList).V.pointOrbitRank x
    ¬ DomainInvariant (B := B) V → b ≤ V.data.a Y - V.pointOrbitRank x →
      V.pointOrbitRank (A.e x) - V.pointOrbitRank x < b

variable {H : Finset (WeightedVariation B.M 0)} {Y : Subvariety B.X} {T : Set B.X}

/-- A single coefficient field serves all applicable sublists. -/
private theorem invariant_sublists (H : Finset W) :
    ∃ S : Finset ℂ, ∀ σ, Fix σ S → ∀ (A : Action B σ) (x : B.X) (K : Finset W), K ⊆ H →
      let V := (sum K.toList).V
      DomainInvariant (B := B) V → V.pointOrbitRank (A.e x) = V.pointOrbitRank x := by
  let I := {K : ↥H.powerset // DomainInvariant (B := B) (sum K.val.toList).V}
  obtain ⟨S, hS⟩ := parameters_all (fun i : I => i.property)
  refine ⟨S, ?_⟩
  intro σ hσ A x K hk V hi
  let i : I := ⟨⟨K, Finset.mem_powerset.mpr hk⟩, hi⟩
  have hh := hS σ hσ i A (point x)
  rw [A.point, Variation.domain_point, Variation.domain_point] at hh
  exact hh

/-- Require the geometric tests at the starting point only. -/
theorem RemainingGain.transport (hf : ∀ U ∈ H, NeatFactor (B := B) z U)
    (hs : T ⊆ (sum H.toList).V.maximalDropsIn Y)
    (hg : RemainingGain (B := B) H Y (testedPoints (B := B) H Y T)) :
    ∃ S : Finset ℂ, ∀ σ, Fix σ S → ∀ (A : Action B σ) (x : B.X),
      x ∈ testedPoints (B := B) H Y T → A.e x ∈ (Y : Set B.X) →
        (sum H.toList).V.data.e (point (A.e x)) < (sum H.toList).V.data.e Y := by
  obtain ⟨P, hP⟩ := parameters_remaining_rank (B := B) H.toList (fun U hu => hf U (Finset.mem_toList.mp hu))
  rw [Finset.toList_toFinset] at hP
  obtain ⟨R, hR⟩ := invariant_sublists (B := B) H
  obtain ⟨F, hF⟩ := hg
  refine ⟨P ∪ R ∪ F, ?_⟩
  intro σ hσ A x hx hy
  let K := remainingFactors (B := B) H Y x
  let V := (sum K.toList).V
  let b := (sum H.toList).V.data.e Y - (sum H.toList).V.pointOrbitRank x
  have hb : 0 < b := by
    unfold b
    rw [← Variation.source_defect_point]
    exact sub_pos.mpr (hs hx.1).2.1
  have hK : K ⊆ H := Finset.filter_subset ..
  have hi := hP σ (fun c hc => hσ c (by simp [hc])) A Y x
    (fun U hu => hx.2.2 U (Finset.mem_toList.mp hu)) K hK (fun _ h => h)
  have hr : V.pointOrbitRank (A.e x) - V.pointOrbitRank x < b := by
    by_cases hv : DomainInvariant (B := B) V
    · have he : V.pointOrbitRank (A.e x) = V.pointOrbitRank x :=
        hR σ (fun c hc => hσ c (by simp [hc])) A x K hK hv
      rw [he, sub_self]
      exact hb
    by_cases hl : b ≤ V.data.a Y - V.pointOrbitRank x
    · exact hF σ (fun c hc => hσ c (by simp [hc])) A x hx hy hv hl
    have := (V.domain_isGreatest Y).2 ⟨A.e x, hy, rfl⟩
    omega
  rw [Variation.source_defect_point]
  unfold V b at hr
  omega

end
end ZilberPink.Coordinates.OrbitLoss

/-!
## Arithmetic tests on isolated minimal lists

On a relative open subset, every point of smaller defect is
tested. Fix the equations of the complement before counting
conjugates. The gain test only concerns a sublist. The degree
bound concerns the full sum on the isolated list.
-/

namespace ZilberPink.Coordinates.OrbitLoss
open Classical Set IrreducibleFactors WeightedVariation ModelConjugation RankSections RationalAdvance
open private OpenIsolatedNondensity.dense_on_open from ZilberPink.Isolation.OpenInputs
noncomputable section
variable {B : ModelObj} {z : B.X} {H : Finset (WeightedVariation B.M 0)}
    {Y : Subvariety B.X} {T : Set B.X}
local notation "V" => WeightedVariation.V (sum H.toList)
local notation "X" => testedPoints (B := B) H Y T

/-- The sublist and degree hypotheses need only hold in the
separated high- and low-level cases of the isolated factor test. -/
def IsolatedArithmetic : Prop := IsolatedFactorTest fun B H Y T =>
  CoversOpenDrops (B := B) (sum H.toList).V Y T →
    let A := testedPoints (B := B) H Y T
    RemainingGain (B := B) H Y A ∧ DegreeBoundOn (B := B) (sum H.toList).V A

private theorem necessary (hf : T.Finite) (ht : T ⊆ (V).maximalDropsIn Y) :
    RemainingGain (B := B) H Y X ∧ DegreeBoundOn (B := B) (V) X := by
  letI := hf.to_subtype
  obtain ⟨S, hS⟩ := parameters_all (fun x : ↥T => ModelConjugation.parameters_closed B (point x.val).isClosed)
  obtain ⟨a, ha⟩ := (hf.image (fun x => lieDenominator (V) (point x))).bddAbove
  refine ⟨⟨S, ?_⟩, fun R => ⟨R, fun _ hi => hi, a, 0, ?_⟩⟩
  · intro σ hσ A x hx _ U b _ _
    have he : A.e x = x := (hS σ hσ ⟨x, hx.1⟩ A).le (mem_image_of_mem _ rfl)
    rw [he, sub_self]
    change 0 < (V).data.e Y - (V).pointOrbitRank x
    rw [← Variation.source_defect_point]
    exact sub_pos.mpr (ht hx.1).2.1
  intro x hx j _ _ _
  simpa only [pow_zero, mul_one] using ha (mem_image_of_mem _ hx.1)

private theorem sufficient (hf : ∀ U ∈ H, NeatFactor (B := B) z U)
    (ht : T ⊆ (V).maximalDropsIn Y) (hd : CoversOpenDrops (B := B) (V) Y T)
    (hg : RemainingGain (B := B) H Y X) (hb : DegreeBoundOn (B := B) (V) X) :
    ¬ (Y : Set B.X) ⊆ closure T := by
  obtain ⟨D, hd, hn, hD⟩ := hd
  obtain ⟨F, hf', hne, hF⟩ := open_avoids_matches H Y hf
  let O := D ∩ F
  have ho : IsOpen O := hd.inter hf'
  have hm : ((Y : Set B.X) ∩ O).Nonempty := Y.isIrreducible.2 _ _ hd hf' hn hne
  have hs : T ∩ O ⊆ X := fun x hx => ⟨hx.1, hF x ⟨(ht hx.1).1, hx.2.2⟩⟩
  obtain ⟨P, hP⟩ := hg.transport hf ht
  obtain ⟨R, hR⟩ := ModelConjugation.parameters_closed B ho.isClosed_compl
  obtain ⟨Q, hQ⟩ := ModelConjugation.parameters_closed B Y.isClosed
  have hi : ∃ S : Finset ℂ, ∀ σ, Fix σ S → ∀ A : Action B σ, ∀ x ∈ T ∩ O, A.e x ∈ T ∩ O := by
    refine ⟨P ∪ R ∪ Q, ?_⟩
    intro σ hσ A x hx
    have hy : A.e x ∈ (Y : Set B.X) :=
      (hQ σ (fun c hc => hσ c (by simp [hc])) A).le (mem_image_of_mem _ (ht hx.1).1)
    have hyO : A.e x ∈ O := by
      by_contra he
      have hc := hR σ (fun c hc => hσ c (by simp [hc])) A
      exact A.e.injective.mem_set_image.mp (hc.ge he) hx.2
    exact ⟨hD (A.e x) ⟨hy, hyO.1⟩ (hP σ (fun c hc => hσ c (by simp [hc])) A x (hs hx) hy), hyO⟩
  have hfin : (T ∩ O).Finite := by
    refine finite_of_degreeBoundOn (V) (Y := Y) (fun _ hx => (V).maximalDropsIn_optimal (ht hx.1)) hi ?_
    intro S
    obtain ⟨U, hu, a, k, h⟩ := hb S
    exact ⟨U, hu, a, k, fun x hx => h x (hs hx)⟩
  intro hh
  obtain ⟨x, hx, he⟩ := ((V).domain_isGreatest Y).1
  have hh' := OpenIsolatedNondensity.dense_on_open ho hm hh
  have hdrop := (ht (hfin.isClosed.closure_subset (hh' hx)).1).2.1
  rw [Variation.source_defect_point, Variation.source_defect_sdim, he] at hdrop
  have : 0 ≤ sdim Y := Int.natCast_nonneg _
  omega

theorem conjecture_iff_isolated_arithmetic : BKU.Conjecture ↔ IsolatedArithmetic := by
  constructor
  · intro h B d z H Y hd he hf ha hr hp
    obtain ⟨hi, hl⟩ := isolated_finiteness h B d z H Y hd he hf ha hr hp
    exact ⟨fun hc _ => necessary (hi hc) inter_subset_right,
      fun hc _ => necessary (hl hc) (fun _ hx => hx.1)⟩
  intro h
  apply conjecture_iff_open_isolated.mpr
  intro B d z H Y hd he hf ha hr hp
  obtain ⟨hi, hl⟩ := h B d z H Y hd he hf ha hr hp
  exact ⟨fun hc hO => sufficient hf inter_subset_right hO (hi hc hO).1 (hi hc hO).2,
    fun hc hO => sufficient hf (fun _ hx => hx.1) hO (hl hc hO).1 (hl hc hO).2⟩

end
end ZilberPink.Coordinates.OrbitLoss
