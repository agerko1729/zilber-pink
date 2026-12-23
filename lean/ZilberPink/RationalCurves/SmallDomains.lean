import ZilberPink.GaugeRigidityFactor
import ZilberPink.RationalCurves.Ternary

namespace ZilberPink.Coordinates.Variation.MonodromySplit

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {d r : ℕ} {M : ProjectiveModel X d} {V : Variation M r} {hs : M.Smooth} {z : X}

/-- Unipotent generation of the moving loop image forces the
filtration-preserving ideal in the moving Lie algebra to vanish. -/
theorem flatIdeal_eq_bot_of_generators (D : V.MonodromySplit hs z)
    (h : D.moving.variation.UnipotentGenerators z) : D.flatIdeal = ⊥ := by
  obtain ⟨G,hG,hg⟩ := h
  exact D.flatIdeal_eq_bot_of_unipotents (fun _ ha => hG ▸ Subgroup.subset_closure ha) hg (by simp [hG])

end ZilberPink.Coordinates.Variation.MonodromySplit

/-!
# Lie dimension for a one-dimensional moving orbit

The grading has rank two on the moving Lie algebra. Its image
and the single bracket of a basis of the image span an ideal.
The Killing complement lies in the kernel of the grading.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Module
noncomputable section

private theorem rank_two_ad {L : Type} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L] (d : L)
    (hd : finrank ℂ (LieAlgebra.ad ℂ L d).range = 2)
    (hs : ∀ x : L, ⁅d, ⁅d, x⁆⁆ = 0 → ⁅d, x⁆ = 0)
    (hv : ∀ J : LieIdeal ℂ L, (∀ x ∈ J, ⁅d, x⁆ = 0) → J = ⊥) :
    finrank ℂ L ≤ 3 := by
  let f := LieAlgebra.ad ℂ L d
  let U := f.range
  have hsup : f.ker ⊔ U = ⊤ := by
    have hi : f.ker ⊓ U = ⊥ := by
      apply bot_unique
      rintro _ ⟨hx, y, rfl⟩
      exact hs y hx
    apply Submodule.eq_top_of_finrank_eq
    have hh := Submodule.finrank_sup_add_finrank_inf_eq f.ker U
    rw [hi, finrank_bot, add_zero] at hh
    exact hh.trans ((add_comm ..).trans f.finrank_range_add_finrank_ker)
  let b := finBasisOfFinrankEq ℂ U hd
  let u : L := b 0
  let v : L := b 1
  let K := U ⊔ Submodule.span ℂ {⁅u,v⁆}
  have rep (x : L) (hx : x ∈ U) : ∃ a c : ℂ, a • u + c • v = x := by
    let w : U := ⟨x,hx⟩
    refine ⟨b.repr w 0, b.repr w 1, ?_⟩
    simpa only [Fin.sum_univ_two, map_add, map_smul] using congrArg U.subtype (b.sum_repr w)
  have pair (x y : L) (hx : x ∈ U) (hy : y ∈ U) : ⁅x,y⁆ ∈ K := by
    obtain ⟨a,c,rfl⟩ := rep x hx
    obtain ⟨s,t,rfl⟩ := rep y hy
    have hm : ⁅u,v⁆ ∈ K := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, zero_add, add_zero,
      ← lie_skew v u]
    exact K.add_mem (K.smul_mem _ (K.smul_mem _ (K.neg_mem hm))) (K.smul_mem _ (K.smul_mem _ hm))
  have act (x y : L) (hy : y ∈ U) : ⁅x,y⁆ ∈ K := by
    have hx : x ∈ f.ker ⊔ U := by rw [hsup]; exact Submodule.mem_top
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp hx
    rw [add_lie]
    refine K.add_mem (Submodule.mem_sup_left ?_) (pair c y hc hy)
    obtain ⟨t,rfl⟩ := hy
    refine ⟨⁅a,t⁆, ?_⟩
    change ⁅d, ⁅a,t⁆⁆ = ⁅a, ⁅d,t⁆⁆
    rw [leibniz_lie, show ⁅d,a⁆ = 0 from ha, zero_lie, zero_add]
  let J : LieIdeal ℂ L := {
    toSubmodule := K
    lie_mem := by
      intro x y hy
      obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp hy
      obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hc
      rw [lie_add, lie_smul, leibniz_lie]
      refine K.add_mem (act x a ha) (K.smul_mem _ (K.add_mem (act _ v (b 1).property) ?_))
      rw [← lie_skew]
      exact K.neg_mem (act _ u (b 0).property) }
  have hJ : J.killingCompl = ⊥ := by
    apply hv
    intro x hx
    have hi : ⁅d,x⁆ ∈ J ⊓ J.killingCompl :=
      ⟨Submodule.mem_sup_left ⟨x, rfl⟩, J.killingCompl.lie_mem hx⟩
    rwa [J.isCompl_killingCompl.inf_eq_bot, LieSubmodule.mem_bot] at hi
  have htop : K = ⊤ := by
    have hh := J.isCompl_killingCompl.sup_eq_top
    rw [hJ, sup_bot_eq] at hh
    exact congrArg LieSubmodule.toSubmodule hh
  have hone : finrank ℂ (Submodule.span ℂ {⁅u,v⁆}) ≤ 1 := by
    simpa using finrank_span_le_card (R := ℂ) ({⁅u,v⁆} : Set L)
  have hh := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span ℂ {⁅u,v⁆})
  rw [show U ⊔ _ = ⊤ from htop, finrank_top, show finrank ℂ U = 2 from hd] at hh
  omega

open Matrix

private theorem grade_kernel {s : ℕ} (a : Fin s → ℤ) {B : Mat s} (hB : B.det ≠ 0)
    (x : Vec s) (hx : (grade 0 a B).mulVec ((grade 0 a B).mulVec x) = 0) :
    (grade 0 a B).mulVec x = 0 := by
  have hu := isUnit_iff_ne_zero.mpr hB
  have he (v : Vec s) (i : Fin s) :
      B⁻¹.mulVec ((grade 0 a B).mulVec v) i = ((2*a i-0 : ℤ) : ℂ) * B⁻¹.mulVec v i := by
    simp only [mulVec_mulVec, grade, ← mul_assoc, B.nonsing_inv_mul hu, one_mul]
    rw [← mulVec_mulVec, mulVec_diagonal]
  have hz : B⁻¹.mulVec ((grade 0 a B).mulVec x) = 0 := by
    funext i
    have h := congrFun (congrArg B⁻¹.mulVec hx) i
    rw [he, mulVec_zero, Pi.zero_apply] at h
    rcases mul_eq_zero.mp h with hi | hi
    · rw [he, hi, zero_mul, Pi.zero_apply]
    exact hi
  simpa only [mulVec_mulVec, ← mul_assoc, B.mul_nonsing_inv hu, one_mul, mulVec_zero] using congrArg B.mulVec hz

variable {S : ModelObj} {r : ℕ} {V : Variation S.M r} {z : S.X}
    (D : V.MonodromySplit S.smooth z)

/-- A one-dimensional moving domain with no ideal of type (0,0)
forces the moving Lie algebra to have dimension at most three. -/
theorem rank_le_three_of_moving_one (ha : D.moving.variation.data.a (whole S.X) = 1)
    (hf : D.flatIdeal = ⊥) : D.s ≤ 3 := by
  let W := D.moving.variation
  let A := grade 0 W.label (W.H z z)
  let e := D.movingLieEquiv ℂ
  obtain ⟨u, hu⟩ := D.grade_inner
  let d := e u
  let f := LieAlgebra.ad ℂ (D.movingLie ℂ) d
  have hB := W.polarized z z (W.covers z)
  have he (x : Vec D.s) : ⁅d, e x⁆ = e (A.mulVec x) := by
    rw [← D.movingLieEquiv_br, ← D.E.adjoint_mulVec, hu]
  let F := (D.E.adjointMap ℂ).comp e.symm.toLinearMap
  let G := W.rational_genericGroup S.smooth z
  have hF : F.range = lieSpace G := by
    unfold F
    rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr e.symm.surjective,
      Submodule.map_top, D.adjointMap_range, D.fullLie]
  have hd : finrank ℂ f.range = 2 := by
    have hc : F.comp f = (GradeProjection.bracket A).comp F := by
      refine LinearMap.ext fun y => ?_
      obtain ⟨x,rfl⟩ := e.surjective y
      change D.E.adjointMap ℂ (e.symm ⁅d, e x⁆) =
        GradeProjection.bracket A (D.E.adjointMap ℂ (e.symm (e x)))
      rw [he, e.symm_apply_apply, e.symm_apply_apply, show A = D.E.adjointMap ℂ u from hu.symm,
        D.E.adjoint_mulVec, D.E.adjoint_br ℂ D.moving_br_matrix]
      rfl
    have hi : Function.Injective F := (D.adjointMap_injective ℂ).comp e.symm.injective
    have h := Filtered.map_add_kernel F f.range
    rw [LinearMap.ker_eq_bot.mpr hi, inf_bot_eq, finrank_bot, add_zero,
      ← LinearMap.range_comp, hc, LinearMap.range_comp, hF] at h
    have hh := grading_orbit_rank G hB (W.torus_subset_genericGroup z)
    rw [← W.domain_eq_generic_rank z, ha] at hh
    change (finrank ℂ ((lieSpace G).map (GradeProjection.bracket A)) : ℤ) = 2*1 at hh
    rw [h] at hh
    omega
  have h₁ (x : D.movingLie ℂ) (hx : ⁅d, ⁅d,x⁆⁆ = 0) : ⁅d,x⁆ = 0 := by
    obtain ⟨v,rfl⟩ := e.surjective x
    rw [he, he, ← e.map_zero] at hx
    rw [he, show A.mulVec v = 0 from grade_kernel W.label hB.basis v (e.injective hx), map_zero]
  have h₂ (J : LieIdeal ℂ (D.movingLie ℂ)) (hJ : ∀ x ∈ J, ⁅d,x⁆ = 0) : J = ⊥ := by
    refine bot_unique (hf ▸ (D.le_flatIdeal_iff J).mpr ?_)
    intro x hx
    apply piece_zero_of_grade hB.basis
    exact e.injective ((he x).symm.trans ((hJ (e x) hx).trans (map_zero e).symm))
  haveI := D.isKilling_movingLie ℂ
  have h := rank_two_ad d hd h₁ h₂
  rwa [← e.finrank_eq, finrank_pi, Fintype.card_fin] at h

/-- Under unipotent generation, one moving orbit direction forces
the moving adjoint to have rank three. -/
theorem rank_three_of_monodromy_one (hp : 0 < V.data.p (whole S.X)) (ha : V.monodromyOrbitRank z ≤ 1)
    (hg : D.moving.variation.UnipotentGenerators z) : D.s = 3 := by
  rw [D.orbitRank_at z] at ha
  have hl := D.period_le_moving (whole S.X)
  exact le_antisymm (D.rank_le_three_of_moving_one (by omega) (D.flatIdeal_eq_bot_of_generators hg))
    (D.rank_eq.symm ▸ V.monodromyDimension_ge_three S.smooth hp z)

end
end ZilberPink.Coordinates.Variation.MonodromySplit

/-!
# Sums with one-dimensional moving domains

The generic orbit of the sum can have large dimension even when
every moving summand has domain dimension one.
-/

namespace ZilberPink.Coordinates.Variation
variable {S : ModelObj}

/-- The orbit dimension contributed by monodromy can only decrease
on a pullback. The choice of marking has no effect on either rank. -/
theorem pullback_monodromyOrbitRank_le {r : ℕ}
    (V : Variation S.M r) {A : ModelObj} {f : A.X → S.X} (hf : A.M.RegularInCharts S.M f)
    (x : A.X) (y : S.X) : (V.pullback hf).monodromyOrbitRank x ≤ V.monodromyOrbitRank y := by
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth S.smooth y
  rw [D.orbitRank_at y,←D.orbitRank_at (f x)]
  exact Filtered.rank_mono _ (fun _ ht => (EndHodge.pack_mem_lieSubspace _).mp
    (V.pullback_monodromySpace_le hf x ((EndHodge.pack_mem_lieSubspace _).mpr ht)))

end ZilberPink.Coordinates.Variation

namespace ZilberPink.Fuchsian.SpinSquare
open Coordinates AffineLine WeightedVariation SpinSweep Set
noncomputable section
variable {S : ModelObj} {w : ℤ} {z : S.X}

private theorem small_orbit_list (L : List (WeightedVariation S.M w))
    (h : ∀ U ∈ L, 0 < U.V.data.p (whole S.X) → U.V.monodromyOrbitRank z ≤ 1 ∧ U.V.UnipotentGenerators z) :
    ∃ K : List (WeightedVariation S.M 0),
      (∀ T ∈ K, 0 < T.V.data.p (whole S.X) → SplitTernary (S:=S) T) ∧ Preserves (B:=S) (sum L) (sum K) := by
  induction L with
  | nil => exact ⟨[],by simp,Preserves.of_both (representation_empty _ _) (representation_empty _ _)⟩
  | cons U L ih =>
    obtain ⟨K,hK,he⟩ := ih (fun T hT => h T (List.mem_cons_of_mem _ hT))
    obtain ⟨D⟩ := U.V.exists_monodromySplit_smooth S.smooth z
    let W := D.moving.weighted
    let C := D.fixed.weighted
    refine ⟨[W,C] ++ K,?_,?_⟩
    · intro T hT hp
      rcases List.mem_append.mp hT with hT|hT
      swap; exact hK T hT hp
      rcases List.mem_cons.mp hT with rfl|hc
      · have hx : 0 < U.V.data.p (whole S.X) := by rwa [←D.moving_period]
        obtain ⟨ha,hg⟩ := h U List.mem_cons_self hx
        have hgen := hg.moving D
        have hr := D.rank_three_of_monodromy_one hx ha hgen
        obtain ⟨G,hG,hu⟩ := hgen
        exact split_of_unipotent_generators (S:=S) hr hp z G hG hu
      rw [List.mem_singleton.mp hc,show C.V.data.p (whole S.X) = 0 from D.zero] at hp
      exact (lt_irrefl _ hp).elim
    rw [sum_append,show sum [W,C] = W.plus (sum [C]) from rfl,sum_singleton]
    exact (Preserves.joint (B:=S) (U:=U) D).plus he

variable {P : Finset ℂ}

theorem small_domains_line (L : List (WeightedVariation (model P) w)) (x : Space P)
    (h : ∀ U ∈ L, 0 < U.V.data.p (whole (Space P)) →
      U.V.monodromyOrbitRank x ≤ 1 ∧ U.V.UnipotentGenerators x) :
    Variation.PullbackZilberPink (A:=LineProduct.base P) (sum L).V := by
  let B := LineProduct.base P
  obtain ⟨K,hK,he⟩ := small_orbit_list (S:=B) L h
  have hk := ((sum K).V.pullbackZilberPink_iff (A:=B)).mp (split_ternary_line K hK)
  apply (Variation.pullbackZilberPink_iff (A:=B) _).mpr
  exact hk.shift 0 (fun Y => (he.orbit Y).trans (add_zero _).symm)

/-- For unipotent generators construct the split systems on the
base. In the neat case the construction can be made on a line. -/
theorem small_domains_on_lines
    (L : List (WeightedVariation S.M w))
    (h : ∀ U ∈ L, 0 < U.V.data.p (whole S.X) → U.V.monodromyOrbitRank z ≤ 1)
    (hm : (sum L).V.UnipotentGenerators z ∨ NeatLevel ((sum L).V.monodromyGroup z)) :
    Variation.FiniteOnLines (S := S) (sum L).V := by
  rcases hm with hu | hn
  · obtain ⟨K,hK,he⟩ := small_orbit_list L (fun U hU hp' => ⟨h U hU hp',hu.summand hU⟩)
    exact Variation.FiniteOnLines.of_orbit (sum L).V
      (fun _ _ hf => ternary_on_line hf K z (fun T ht hp' => .inl (hK T ht hp'))) he.orbit
  intro P f hf
  let B := LineProduct.base P
  let x := Classical.arbitrary (Space P)
  change (WeightedVariation.pullback hf (sum L)).V.FiniteOptima
  rw [pullback_sum]
  apply (Variation.pullbackZilberPink_iff (A:=B) _).mp
  apply small_domains_line _ x
  intro W hW hp'
  obtain ⟨U,hU,rfl⟩ := List.mem_map.mp hW
  change 0 < (U.V.pullback hf).data.p (whole (Space P)) at hp'
  rw [U.V.pullback_period hf S.smooth] at hp'
  refine ⟨(U.V.pullback_monodromyOrbitRank_le (A:=B) (S:=S) hf x z).trans
    (h U hU (hp'.trans_le (U.V.period_mono (le_whole _)))),?_⟩
  exact unipotentGenerators_of_neat _ _ ((hn.summand hU).pullback hf x)

theorem small_domains_unirational {d : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}
    {φ : (AffinePrincipal.obj p hp).X → S.X}
    (hφ : (AffinePrincipal.obj p hp).M.RegularInCharts S.M φ) (hs : DenseRange φ)
    (L : List (WeightedVariation S.M w))
    (h : ∀ U ∈ L, 0 < U.V.data.p (whole S.X) → U.V.monodromyOrbitRank z ≤ 1)
    (hm : (sum L).V.UnipotentGenerators z ∨ NeatLevel ((sum L).V.monodromyGroup z))
    (hd : (sum L).V.data.p (whole S.X) ≤ 1) :
    Variation.PullbackZilberPink (A:=S) (sum L).V :=
  (sum L).V.finite_of_period_lines hφ hs hd (fun P f hf _ => small_domains_on_lines L h hm P f hf)

end
end ZilberPink.Fuchsian.SpinSquare

namespace ZilberPink.Coordinates.BKU

open Set AffineLine WeightedVariation DomainQuotient Fuchsian.SpinSquare
noncomputable section

/-- No lattice rank bound or rationality assumption on the Lie ideals.
The orbit bound applies individually on the moving parts. -/
theorem small_domains_line {P : Finset ℂ} {w : ℤ} (L : List (WeightedVariation (model P) w)) (x : Space P)
    (h : ∀ U ∈ L, 0 < U.V.data.p (whole (Space P)) → U.V.monodromyOrbitRank x ≤ 1)
    (Γ : Subgroup (RationalChange (sum L).r)) (hg : (sum L).V.monodromyGroup x ≤ Γ)
    (hl : (sum L).V.ArithmeticLevel (smooth P) x Γ) (hp : IsProperMap ((sum L).V.hodgePeriodMap hg (smooth P)))
    (hm : (sum L).V.UnipotentGenerators x ∨ NeatLevel ((sum L).V.monodromyGroup x)) :
    (maximalMembers (atypical (sum L).V hg)).Finite ∧ ZilberPink.locus (atypical (sum L).V hg) ≠ univ := by
  have hu := hm.elim id (unipotentGenerators_of_neat _ _)
  have hf := Fuchsian.SpinSquare.small_domains_line L x (fun U hU hpos => ⟨h U hU hpos, hu.summand hU⟩)
  exact of_pullbackZilberPink (S:=LineProduct.base P) hf x Γ hg hl hp

/-- A single period curve on a unirational base. The joint Hodge
domain can have dimension greater than one. -/
theorem small_domains_period_curve {S : ModelObj} {d : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}
    {φ : (AffinePrincipal.obj p hp).X → S.X}
    (hφ : (AffinePrincipal.obj p hp).M.RegularInCharts S.M φ) (hs : DenseRange φ)
    {w : ℤ} (L : List (WeightedVariation S.M w)) (z : S.X)
    (h : ∀ U ∈ L, 0 < U.V.data.p (whole S.X) → U.V.monodromyOrbitRank z ≤ 1)
    (hd : (sum L).V.data.p (whole S.X) ≤ 1)
    (Γ : Subgroup (RationalChange (sum L).r)) (hg : (sum L).V.monodromyGroup z ≤ Γ)
    (hl : (sum L).V.ArithmeticLevel S.smooth z Γ) (hf : IsProperMap ((sum L).V.hodgePeriodMap hg S.smooth))
    (hm : (sum L).V.UnipotentGenerators z ∨ NeatLevel ((sum L).V.monodromyGroup z)) :
    (maximalMembers (atypical (sum L).V hg)).Finite ∧ ZilberPink.locus (atypical (sum L).V hg) ≠ univ :=
  of_pullbackZilberPink (small_domains_unirational hφ hs L h hm hd) z Γ hg hl hf

end
end ZilberPink.Coordinates.BKU
