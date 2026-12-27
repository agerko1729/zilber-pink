import ZilberPink.MovingPeriods.SeparateFactors
import ZilberPink.Isolation.PairEstimates
import ZilberPink.ModelConjugation.MaximalSpecial

/-!
# Bounds on conjugate orbit dimensions

Use one finite set of complex coefficients for all points and all
subcollections. There are two ways to bound the orbit loss at a
conjugate. One uses a maximal proper special member through the
original point. The other uses the moving member of exact point rank
on a product with separate slots. Its restricted monodromy rank is
preserved by conjugation. The stationary contribution on the
conjugate is bounded by the sum of individual rank gaps.

The bounds can be combined on disjoint subcollections. They control
rank, leaving the field degrees and the sizes of defining equations
unestimated.
-/

namespace ZilberPink.Coordinates.OrbitLoss

open Set Classical ModelConjugation IrreducibleFactors
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) {x z : B.X}
local notation "E" => whole B.X
local notation "M" => maximalMembers (properSpecial (B := B) V)

/-- A lower bound on the individual orbit dimension lost after conjugating
the point. All conditions refer to the original point. -/
def ProtectedLoss (x : B.X) (k : ℤ) : Prop :=
  k ≤ 0 ∨ (DomainInvariant (B := B) V ∧ k ≤ V.data.a E - V.pointOrbitRank x) ∨
    ∃ Z ∈ M, x ∈ (Z : Set B.X) ∧ k ≤ V.data.a E - V.data.a Z ∧
      (0 < V.data.p Z ∨ (sdim Z + 1 = sdim E ∧ 2 ≤ V.data.p E))

/-- The finite parameter set depends only on the system. -/
theorem parameters_protected_loss (hs : NoProperRationalIdeal (lieSpace (V.rational_algebraicMonodromy z))) :
    ∃ S : Finset ℂ, ∀ σ, Fix σ S → ∀ (A : Action B σ) (x : B.X) (k : ℤ),
      ProtectedLoss (B := B) V x k → k ≤ V.data.a E - V.pointOrbitRank (A.e x) := by
  obtain ⟨P, hP⟩ := (V.simple_detects (B := B) hs).conjugate_maximal
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset ℂ, ∀ σ, Fix σ Q → ∀ (A : Action B σ) Z,
      DomainInvariant (B := B) V → V.data.a (A.var Z) = V.data.a Z := by
    by_cases h : DomainInvariant (B := B) V
    · obtain ⟨Q, hQ⟩ := h
      exact ⟨Q, fun σ ht A Z _ => hQ σ ht A Z⟩
    exact ⟨∅, fun _ _ _ _ hi => (h hi).elim⟩
  let F := {Z : Subvariety B.X | sdim Z + 1 = sdim E ∧ V.data.p Z = 0 ∧ 2 ≤ V.data.p E}
  have hf : F.Finite := by
    by_cases h : 2 ≤ V.data.p E
    · exact (finite_contracted_divisors V h).subset (fun _ hh => ⟨hh.1, hh.2.1⟩)
    exact finite_empty.subset (fun _ hh => (h hh.2.2).elim)
  letI := hf.to_subtype
  obtain ⟨T, hT⟩ := parameters_all fun Z : F => parameters_closed B Z.val.isClosed
  refine ⟨P ∪ Q ∪ T, fun σ hσ A x k h => ?_⟩
  rcases h with hk | ⟨hi, hk⟩ | ⟨Z, hZ, hx, hk, hp⟩
  · exact hk.trans (sub_nonneg.mpr ((V.domain_isGreatest E).2 ⟨A.e x, mem_univ _, rfl⟩))
  · have he := hQ σ (fun c hc => hσ c (by simp [hc])) A (point x) hi
    rw [A.point, V.domain_point, V.domain_point] at he
    rwa [he]
  have ha : V.data.a (A.var Z) = V.data.a Z := by
    by_cases h : 0 < V.data.p Z
    · exact ((hP σ (fun c hc => hσ c (by simp [hc]))).2 A Z).2 hZ h
    obtain ⟨hd, hr⟩ := hp.resolve_left h
    have he : V.data.p Z = 0 := le_antisymm (le_of_not_gt h) (Int.natCast_nonneg _)
    have hF : Z ∈ F := ⟨hd, he, hr⟩
    have hZ' : A.var Z = Z :=
      SetLike.coe_injective (hT σ (hσ.mono Finset.subset_union_right) ⟨Z, hF⟩ A)
    rw [hZ']
  have hh := (V.domain_isGreatest (A.var Z)).2 ⟨A.e x, (A.mem Z x).mpr hx, rfl⟩
  omega

/-- At the boundary an uncontrolled strict loss occurs only on a maximal
proper special member of period dimension zero and precisely the expected
codimension. Away from the boundary every maximal ancestor moves. -/
theorem protected_or_contracted {p k : ℤ} (hp : V.PeriodCodimAt (B := B) x p)
    (hd : V.pointOrbitRank x < V.data.a E) (hle : V.data.a E - V.pointOrbitRank x ≤ p)
    (hk : ∀ t : B.X, V.pointOrbitRank t < V.data.a E → k ≤ V.data.a E - V.pointOrbitRank t) :
    ProtectedLoss (B := B) V x k ∨
      (V.data.a E - V.pointOrbitRank x = p ∧ (p ≠ 1 ∨ V.data.p E ≤ 1) ∧
        ∃ Z ∈ M, x ∈ (Z : Set B.X) ∧ V.data.a Z = V.pointOrbitRank x ∧
          sdim Z + p = sdim E ∧ V.data.p Z = 0) := by
  have hi : x ∈ strictDrops (B := B) V := hd
  rw [strictDrops_eq_locus V] at hi
  obtain ⟨U, hU, hxU⟩ := mem_iUnion₂.mp hi
  have inc := sdim_strictMono B.smooth.1
  obtain ⟨Z, hZ, hUZ⟩ := exists_maximal_above sdim (properSpecial (B := B) V) (sdim E)
    (fun _ h => (inc h.2).le) (fun _ _ _ _ h => inc h) hU
  have hx := hUZ hxU
  obtain ⟨t, _, ht⟩ := (V.domain_isGreatest Z).1
  have hk' := hk t (ht.trans_lt (V.domain_lt_of_special_smooth B.smooth hZ.1.1 hZ.1.2))
  rw [ht] at hk'
  by_cases hr : 0 < V.data.p Z
  · exact .inl (.inr (.inr ⟨Z, hZ, hx, hk', .inl hr⟩))
  have he : V.data.p Z = 0 := le_antisymm (le_of_not_gt hr) (Int.natCast_nonneg _)
  have hg := (V.domain_isGreatest Z).2 ⟨x, hx, rfl⟩
  have hf := hp Z hx he
  have hc := (V.data_bounds B.smooth).codim_le hZ.1.1 (le_whole Z)
  change sdim E - sdim Z ≤ V.data.a E - V.data.a Z at hc
  by_cases h₁ : p = 1 ∧ 2 ≤ V.data.p E
  · exact .inl (.inr (.inr ⟨Z, hZ, hx, hk', .inr ⟨by omega, h₁.2⟩⟩))
  exact .inr ⟨by omega, by omega, Z, hZ, hx, by omega, by omega, he⟩

/-- In period dimension at least two, unit losses are protected
even on exceptional period fibers. -/
theorem protected_one (hp : 2 ≤ V.data.p E) (hd : V.data.a E - V.pointOrbitRank x = 1) :
    ProtectedLoss (B := B) V x 1 := by
  have hi : V.PeriodCodimAt (B := B) x 1 := by
    intro Z _ he
    have hl : Z < E := lt_of_le_of_ne (le_whole _) (fun h => by rw [h] at he; omega)
    have := sdim_strictMono B.smooth.1 hl
    omega
  exact (protected_or_contracted V hi (by omega) hd.le fun _ ht => by omega).resolve_right
    (fun h => by rcases h.2.1 with e | e <;> omega)

/-- An upper bound from the ranks of moving maximal ancestors.
It need not control the rank of a conjugate without a moving witness. -/
def AncestorGap (x : B.X) (g : ℤ) : Prop :=
  0 ≤ g ∧ (DomainInvariant (B := B) V ∨
    ∀ Z ∈ M, x ∈ (Z : Set B.X) → 0 < V.data.p Z → V.data.a Z ≤ V.pointOrbitRank x + g)

theorem ancestorGap_of_unit (hx : V.data.a E - V.pointOrbitRank x ≤ 1) :
    AncestorGap (B := B) V x 0 := by
  refine ⟨le_rfl, .inr (fun Z hZ _ _ => ?_)⟩
  have := V.domain_lt_of_special_smooth B.smooth hZ.1.1 hZ.1.2
  omega

theorem parameters_ancestor_gap (hs : NoProperRationalIdeal (lieSpace (V.rational_algebraicMonodromy z))) :
    ∃ S : Finset ℂ, ∀ σ, Fix σ S → ∀ (A : Action B σ) (x : B.X) (Z : Subvariety B.X) (g : ℤ),
      x ∈ (Z : Set B.X) → V.pointOrbitRank x = V.data.a Z → 0 < V.data.p Z →
      AncestorGap (B := B) V x g → V.data.a (A.var Z) ≤ V.data.a Z + g := by
  obtain ⟨S, hS⟩ := parameters_protected_loss (B := B) V hs
  refine ⟨S, fun σ hσ A x Z g hx hr hp ⟨hg, h⟩ => ?_⟩
  obtain ⟨t, ⟨y, hy, rfl⟩, ht⟩ := (V.domain_isGreatest (A.var Z)).1
  let k := V.data.a E - V.data.a Z - g
  have hk : ProtectedLoss (B := B) V y k := by
    rcases le_or_gt k 0 with hu | hu
    · exact .inl hu
    rcases h with hi | hi
    · have := (V.domain_isGreatest Z).2 ⟨y, hy, rfl⟩
      exact .inr (.inl ⟨hi, by unfold k; omega⟩)
    obtain ⟨T, hT, hl, he⟩ := V.exists_special_above B.smooth.1 Z
    have hd : T ∈ properSpecial (B := B) V := by
      refine ⟨hT, lt_of_le_of_ne (le_whole T) ?_⟩
      have := V.domain_eq_smooth B.smooth hl he.symm
      rintro rfl
      unfold k at hu
      omega
    have inc := sdim_strictMono B.smooth.1
    obtain ⟨R, hR, hTR⟩ := exists_maximal_above sdim (properSpecial (B := B) V) (sdim E)
      (fun _ h => (inc h.2).le) (fun _ _ _ _ h => inc h) hd
    have hm := hp.trans_le (V.period_mono (hl.trans hTR))
    have hh := hi R hR (hTR (hl hx)) hm
    exact .inr (.inr ⟨R, hR, hTR (hl hy), by unfold k; omega, .inl hm⟩)
  have hi := hS σ hσ A y k hk
  unfold k at hi
  omega

end
end ZilberPink.Coordinates.OrbitLoss

/-! ## Conjugating a moving member of exact rank -/

namespace ZilberPink.Coordinates.SeparateFactors
open Set Classical WeightedVariation OwnEnvelope OrbitLoss PairLoss ModelConjugation
open private Variation.empty_orbit from ZilberPink.Geometric.Factors
open private OrbitLoss.invariant_sublists from ZilberPink.Isolation.Arithmetic
noncomputable section

variable {B : ModelObj} {z x : B.X} {H K I : Finset (WeightedVariation B.M 0)} {Y : Subvariety B.X}
local notation "E" => whole B.X

private theorem stationary_list (L : List (WeightedVariation B.M 0)) (Z : Subvariety B.X) :
    (sum L).V.data.a Z - (sum L).V.restrictedMonodromyRank Z ≤
      (L.map (fun U => U.V.data.a Z - U.V.restrictedMonodromyRank Z)).sum := by
  induction L with
  | nil =>
    change (empty B.M 0).V.data.a Z - (empty B.M 0).V.restrictedMonodromyRank Z ≤ 0
    rw [Variation.empty_orbit]
    exact sub_nonpos.mpr ((Int.natCast_nonneg _).trans ((empty B.M 0).V.restrictedMonodromyRank_bounds Z).1)
  | cons U L ih =>
    exact ((Variation.plus_monodromy_bounds U (sum L) Z).2).trans (add_le_add_right ih _)

private theorem projected_gain {A T₀ : ModelObj} (U : WeightedVariation A.M 0) {s : A.X}
    (hs : NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy s)))
    {f : T₀.X → A.X} (hf : T₀.M.RegularInCharts A.M f) :
    ∃ S : Finset ℂ, ∀ σ, Fix σ S → ∀ (D : Action T₀ σ) (H : Action A σ),
      (∀ x, f (D.e x) = H.e (f x)) ∧ ∀ (x : T₀.X) (Z : Subvariety T₀.X) (g : ℤ),
      x ∈ (Z : Set T₀.X) → (U.V.pullback hf).pointOrbitRank x = (U.V.pullback hf).data.a Z →
      0 < (U.V.pullback hf).data.p Z → AncestorGap (B := A) U.V (f x) g →
      (U.V.pullback hf).data.a (D.var Z) ≤ (U.V.pullback hf).data.a Z + g := by
  obtain ⟨S, hS⟩ := parameters_map T₀ A hf
  obtain ⟨T, hT⟩ := parameters_ancestor_gap U.V hs
  refine ⟨S ∪ T, fun σ hσ D H => ?_⟩
  have he := hS σ (hσ.mono Finset.subset_union_left) D H
  refine ⟨he, fun x Z g hx hr hp hh => ?_⟩
  rw [(U.V.pullback_ranks hf A.smooth Z).2] at hr ⊢
  rw [U.V.pullback_period hf A.smooth Z] at hp
  have hi : hf.imageClosure (D.var Z) = H.var (hf.imageClosure Z) :=
    hf.imageClosure_action D.e H.e (fun x => (he x).symm) Z
  rw [(U.V.pullback_ranks hf A.smooth _).2, hi]
  exact hT σ (hσ.mono Finset.subset_union_right) H (f x) _ g (subset_closure ⟨x, hx, rfl⟩) hr hp hh

/-- All choices of bounds on the individual gaps are tested over the
same finite set of coefficients. -/
private theorem parameters_exact (hf : MovingSimple (B := B) z K) :
    ∃ S : Finset ℂ, ∀ σ, Fix σ S → ∀ (A : Action B σ) (x : B.X)
      (Z : Subvariety (Space B K).X) (g : WeightedVariation B.M 0 → ℤ),
      diagonal B K.card x ∈ (Z : Set (Space B K).X) →
      (joint K).V.pointOrbitRank (diagonal B K.card x) = (joint K).V.data.a Z →
      (joint K).V.restrictedMonodromyRank (A := Space B K) Z = (joint K).V.data.a Z →
      (∀ U ∈ K, 0 < (term K U).V.data.p Z) → (∀ U ∈ K, AncestorGap (B := B) U.V x (g U)) →
      (sum K.toList).V.pointOrbitRank (A.e x) - (sum K.toList).V.pointOrbitRank x ≤ ∑ U ∈ K, g U := by
  let C := Space B K
  obtain ⟨P, hP⟩ := parameters_all fun i : ↥K =>
    projected_gain (A := B) (T₀ := C) i.val (hf i.val i.property).1 (regular K i.val)
  obtain ⟨T, hT⟩ := parameters_all fun i : ↥K => invariant_monodromy (B := C) (term K i.val).V
  obtain ⟨R, hR⟩ := conjugate_dimensions (B := C) (joint K).V
  refine ⟨P ∪ T ∪ R, fun σ hσ A x Z g hz hr hm hp hg => ?_⟩
  obtain ⟨⟨D⟩, hD⟩ := hR σ (hσ.mono Finset.subset_union_right)
  have he := hP σ (fun c hc => hσ c (by simp [hc]))
  have ht := hT σ (fun c hc => hσ c (by simp [hc]))
  let t := diagonal B K.card x
  have heq : D.e t = diagonal B K.card (A.e x) := by
    refine ext (B := B) (K := K) (fun U hu => ?_)
    exact ((he ⟨U, hu⟩ D A).1 t).trans ((congrArg A.e (at_diagonal hu x)).trans (at_diagonal hu _).symm)
  have h₁ (U : WeightedVariation B.M 0) (hu : U ∈ K) :
      (term K U).V.data.a (D.var Z) - (term K U).V.restrictedMonodromyRank (A := C) (D.var Z) ≤ g U := by
    have hu' := projects hu
    have hd : AncestorGap (B := B) U.V (slot K U t) (g U) := (at_diagonal hu x).symm ▸ hg U hu
    have hi : (term K U).V.data.a (D.var Z) ≤ (term K U).V.data.a Z + g U :=
      (he ⟨U, hu⟩ D A).2 t Z (g U) hz (hu'.max_of_max C.smooth hz hr) (hp U hu) hd
    have hj : (term K U).V.restrictedMonodromyRank (A := C) (D.var Z) = (term K U).V.data.a Z :=
      (ht ⟨U, hu⟩ D Z).trans (represented_moving_on (B := C) (W := joint K) (U := term K U) hu' hm)
    omega
  have hc := stationary_list (B := C) (K.toList.map (term K)) (D.var Z)
  rw [List.map_map, Finset.sum_map_toList] at hc
  have h₂ : (joint K).V.data.a (D.var Z) - (joint K).V.restrictedMonodromyRank (A := C) (D.var Z) ≤
      ∑ U ∈ K, g U := hc.trans (Finset.sum_le_sum h₁)
  have h₃ : (sum K.toList).V.pointOrbitRank (A.e x) ≤ (joint K).V.data.a (D.var Z) :=
    ((joint K).V.domain_isGreatest (D.var Z)).2 ⟨D.e t, (D.mem Z t).mpr hz, heq.symm ▸ point_diagonal K (A.e x)⟩
  rw [(hD D Z).1, hm, ← hr, point_diagonal] at h₂
  omega

/-- An upper bound without any invariance or excess guard. On a
subcollection satisfying the strict contraction test, new dependencies
among nonmaximal factors require no extra term. The coefficients are
independent of the input, the point and the subcollection. -/
theorem parameters_gain (hf : MovingSimple (B := B) z H) (ha : Additive (B := B) H) :
    ∃ S : Finset ℂ, ∀ σ, Fix σ S → ∀ (A : Action B σ) (Y : Subvariety B.X) (x : B.X),
    (sum H.toList).V.data.a Y = (sum H.toList).V.data.a E → BoundsOn (B := B) H Y x →
    ∀ K ⊆ H, BelowDepth K Y x → ∀ g : WeightedVariation B.M 0 → ℤ,
      (∀ U ∈ K, AncestorGap (B := B) U.V x (g U)) →
      (sum K.toList).V.pointOrbitRank (A.e x) - (sum K.toList).V.pointOrbitRank x ≤ ∑ U ∈ K, g U := by
  obtain ⟨S, hS⟩ := parameters_all fun i : ↥H.powerset =>
    parameters_exact (K := i.val) (fun U hu => hf U (Finset.mem_powerset.mp i.property hu))
  refine ⟨S, fun σ hσ A Y x hy hb K hk hl g hg => ?_⟩
  obtain ⟨Z, _, hz, hr, hm, hp⟩ := exact_moving ha hy hb hk hl
  exact hS σ hσ ⟨K, Finset.mem_powerset.mpr hk⟩ A x Z g hz hr hm hp hg

/-! ## A numerical bound from the individual losses and adjoint levels -/

/-- For the estimate on moving members, subtract one from each
positive loss, or two at adjoint level greater than one. -/
def allowance (B : ModelObj) (x : B.X) (U : WeightedVariation B.M 0) : ℤ :=
  max 0 (U.V.data.a (whole B.X) - U.V.pointOrbitRank x -
    (if LevelAtMostOne (B := B) U.V then 1 else 2))

theorem allowance_bound {U : WeightedVariation B.M 0} (hf : U.V.FullMonodromyLie B.smooth z)
    (hs : NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z)))
    {R : Subvariety B.X} (hR : U.V.data.a R < U.V.data.a E) :
    U.V.data.a R - U.V.pointOrbitRank x ≤ allowance B x U := by
  unfold allowance
  refine le_trans ?_ (le_max_right _ _)
  split
  · omega
  rename_i hh
  obtain ⟨t, _, ht⟩ := (U.V.domain_isGreatest R).1
  have hn : U.V.data.a E - U.V.pointOrbitRank t ≠ 1 :=
    fun he => hh (level_of_unit_loss U.V hf hs he)
  omega

theorem ancestorGap_allowance {U : WeightedVariation B.M 0} (hf : U.V.FullMonodromyLie B.smooth z)
    (hs : NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z))) :
    AncestorGap (B := B) U.V x (allowance B x U) := by
  refine ⟨le_max_left _ _, .inr (fun R hR _ _ => ?_)⟩
  have := allowance_bound (x := x) hf hs (U.V.domain_lt_of_special_smooth B.smooth hR.1.1 hR.1.2)
  omega

/-! ## Combining disjoint lower bounds for the loss -/

/-- On a generically additive ambient base disjoint subcollections
give additive lower bounds on the loss. -/
theorem score_union_ge (ha : Additive (B := B) H) (hi : I ∪ K ⊆ H) (hd : Disjoint I K) (x : B.X) :
    score (point x) E I + score (point x) E K ≤ score (point x) E (I ∪ K) := by
  let U := sum I.toList
  let V := sum K.toList
  have hs : (U.plus V).V.LocalHodgeRepresentation (sum (I ∪ K).toList).V := by
    refine representation_sum _ fun T ht => ?_
    rcases Finset.mem_union.mp (Finset.mem_toList.mp ht) with h | h
    · exact (MovingField.left U V).trans (quotient_of_mem (Finset.mem_toList.mpr h)).representation
    exact (MovingField.right U V).trans (quotient_of_mem (Finset.mem_toList.mpr h)).representation
  have ht : (sum (I ∪ K).toList).V.data.a (point x) ≤
      (sum I.toList).V.data.a (point x) + (sum K.toList).V.data.a (point x) :=
    (hs.orbit_le (point x)).trans (U.V.directSum_domain_le V.V (U.weight.trans V.weight.symm) _)
  have he : (sum (I ∪ K).toList).V.data.a E = (sum I.toList).V.data.a E + (sum K.toList).V.data.a E := by
    rw [additive_rank ha hi, additive_rank ha (Finset.subset_union_left.trans hi),
      additive_rank ha (Finset.subset_union_right.trans hi), Finset.sum_union hd]
  simp only [score, loss]
  omega

/-- Lower bounds that use only data at the original point.
The union rule lets different subcollections use different bounds. -/
inductive Retained (B : ModelObj) (Y : Subvariety B.X) (x : B.X) :
    Finset (WeightedVariation B.M 0) → ℤ → Prop
  | single (U : WeightedVariation B.M 0) (k : ℤ) (h : ProtectedLoss (B := B) U.V x k) :
      Retained B Y x {U} k
  | moving (K : Finset (WeightedVariation B.M 0)) (g : WeightedVariation B.M 0 → ℤ)
      (h : BelowDepth K Y x) (hg : ∀ U ∈ K, AncestorGap (B := B) U.V x (g U)) :
      Retained B Y x K (score (point x) Y K - ∑ U ∈ K, g U)
  | invariant (K : Finset (WeightedVariation B.M 0)) (h : DomainInvariant (B := B) (sum K.toList).V) :
      Retained B Y x K (score (point x) Y K)
  | union {I K : Finset (WeightedVariation B.M 0)} {a b : ℤ}
      (h : Retained B Y x I a) (k : Retained B Y x K b) (hd : Disjoint I K) :
      Retained B Y x (I ∪ K) (a + b)

theorem parameters_retained (hf : MovingSimple (B := B) z H) (ha : Additive (B := B) H) :
    ∃ S : Finset ℂ, ∀ σ, Fix σ S → ∀ (A : Action B σ) (Y : Subvariety B.X) (x : B.X),
    (sum H.toList).V.data.a Y = (sum H.toList).V.data.a E → BoundsOn (B := B) H Y x →
    ∀ K ⊆ H, ∀ k : ℤ, Retained B Y x K k → k ≤ score (point (A.e x)) Y K := by
  obtain ⟨P, hP⟩ := parameters_gain hf ha
  obtain ⟨Q, hQ⟩ := parameters_all fun i : ↥H => parameters_protected_loss i.val.V (hf i.val i.property).1
  obtain ⟨R, hR⟩ := OrbitLoss.invariant_sublists (B := B) H
  refine ⟨P ∪ Q ∪ R, fun σ hσ A Y x hy hb K hk k hr => ?_⟩
  have eq (T : Finset (WeightedVariation B.M 0)) (ht : T ⊆ H) :
      score (point (A.e x)) Y T = score (point (A.e x)) E T := by
    rw [score, score, loss, loss, rank_eq_subset hy ht]
  rw [eq K hk]
  induction hr with
  | single U k h =>
    rw [score_singleton (le_whole _) U, loss, Variation.domain_point]
    exact hQ σ (fun c hc => hσ c (by simp [hc])) ⟨U, hk (Finset.mem_singleton_self _)⟩ A x k h
  | moving K g h hg =>
    have hh := hP σ (fun c hc => hσ c (by simp [hc])) A Y x hy hb K hk h g hg
    simp only [score, loss, Variation.domain_point, rank_eq_subset hy hk]
    omega
  | invariant K h =>
    have hh := hR σ (hσ.mono Finset.subset_union_right) A x K hk h
    simp only [score, loss, Variation.domain_point, rank_eq_subset hy hk]
    omega
  | union h k hd ih ik =>
    exact (add_le_add (ih (Finset.subset_union_left.trans hk))
      (ik (Finset.subset_union_right.trans hk))).trans (score_union_ge ha hk hd _)

/-- Remove the conjugation test on any remaining sublist with enough
retained loss. The strict margin is the original whole-list excess. -/
theorem remainingGain (hf : MovingSimple (B := B) z H) (ha : Additive (B := B) H)
    (hy : (sum H.toList).V.data.a Y = (sum H.toList).V.data.a E) {T : Set B.X}
    (ht : ∀ x ∈ T, BoundsOn (B := B) H Y x)
    (hs : ∀ x ∈ T,
      let K := remainingFactors (B := B) H Y x
      ∃ k, Retained B Y x K k ∧
        score (point x) Y K - k < (sum H.toList).V.data.e Y - (sum H.toList).V.pointOrbitRank x) :
    RemainingGain (B := B) H Y T := by
  obtain ⟨S, hS⟩ := parameters_retained hf ha
  refine ⟨S, fun σ hσ A x hx _ _ _ => ?_⟩
  let K := remainingFactors (B := B) H Y x
  obtain ⟨k, hk, hl⟩ := hs x hx
  have hh := hS σ hσ A Y x hy (ht x hx) K (Finset.filter_subset ..) k hk
  change score (point x) Y K - k < _ at hl
  change (sum K.toList).V.pointOrbitRank (A.e x) - (sum K.toList).V.pointOrbitRank x <
    (sum H.toList).V.data.e Y - (sum H.toList).V.pointOrbitRank x
  simp only [score, loss, Variation.domain_point] at hh hl
  omega

/-- If the losses are at most one in each factor, the strict
depth test protects the rank of every subcollection at a strict
point drop. This also implies the guarded remaining-gain test.

For minimal isolated losses, `belowDepth_of_excess` and
`belowDepth_of_dimension` give numerical sufficient conditions. -/
theorem remainingGain_of_units (hf : MovingSimple (B := B) z H) (ha : Additive (B := B) H)
    (hy : (sum H.toList).V.data.a Y = (sum H.toList).V.data.a E) :
    ∃ O : Set B.X, IsOpen O ∧ ((Y : Set B.X) ∩ O).Nonempty ∧
      let T := {x ∈ (Y : Set B.X) ∩ O |
        (sum H.toList).V.pointOrbitRank x < (sum H.toList).V.data.e Y ∧
        BelowDepth H Y x ∧ ∀ U ∈ H, U.V.data.a E - U.V.pointOrbitRank x ≤ 1}
      RemainingGain (B := B) H Y T ∧
        ∃ S : Finset ℂ, ∀ σ, Fix σ S → ∀ (A : Action B σ) (x : B.X), x ∈ T →
          ∀ K ⊆ H, (sum K.toList).V.pointOrbitRank (A.e x) ≤ (sum K.toList).V.pointOrbitRank x := by
  obtain ⟨O, ho, hn, hO⟩ := simultaneous hf ha hy
  refine ⟨O, ho, hn, ?_⟩
  intro T
  obtain ⟨S, hS⟩ := parameters_gain hf ha
  have rank : ∀ σ, Fix σ S → ∀ (A : Action B σ) (x : B.X), x ∈ T →
      ∀ K ⊆ H, (sum K.toList).V.pointOrbitRank (A.e x) ≤ (sum K.toList).V.pointOrbitRank x := by
    rintro σ hσ A x ⟨hx, _, hl, hu⟩ K hk
    have h := hS σ hσ A Y x hy (hO x hx) K hk (fun D hd => hl D (hd.trans hk))
      (fun _ => 0) (fun U ht => ancestorGap_of_unit U.V (hu U (hk ht)))
    rw [Finset.sum_const_zero] at h
    exact sub_nonpos.mp h
  refine ⟨⟨S, fun σ hσ A x hx _ _ _ => ?_⟩, S, rank⟩
  let K := remainingFactors (B := B) H Y x
  exact (sub_nonpos.mpr (rank σ hσ A x hx K (Finset.filter_subset ..))).trans_lt (sub_pos.mpr hx.2.1)

end
end ZilberPink.Coordinates.SeparateFactors
