import ZilberPink.Geometric.Spread
import ZilberPink.AndreOort.Pullbacks
import ZilberPink.ModularIndices.Heights
import ZilberPink.ModularIndices.Envelopes

/-!
# Finiteness with at most one remaining algebraic relation

The exceptional classes and any fixed finite list of Hecke classes
are allowed. Count only further algebraic constants that match a
distinct constant. The bound of two slots permits one unordered pair.
-/

/-!
## Selected optima on regular pullbacks of Legendre powers

Finiteness on every irreducible target input suffices. The test
on a source member is made on the closure of its image.
-/

namespace ZilberPink.Legendre.HeckeExcess.Orbit
open Set Coordinates TriangleCusp
noncomputable section

variable {k : ℕ} {B : ModelObj} {f : B.X → (power k).X}
  (hf : B.M.RegularInCharts (power k).M f)

theorem finite_selected_pullbacks (P : Subvariety (power k).X → Prop)
    (hP : ∀ Y : Subvariety (power k).X, {Z ∈ optima (joint k).V.data.e (inside (Y : Set _)) | P Z}.Finite)
    {X : Set B.X} (hX : IsClosed X) :
    {Z ∈ optima ((joint k).V.pullback hf).data.e (inside X) ∪
      optima ((joint k).V.pullback hf).data.δ (inside X) | P (hf.imageClosure Z)}.Finite := by
  have hs := Variation.finite_selected_pullback (joint k).V hf P hP hX
  have hp : {Z ∈ optima ((joint k).V.pullback hf).data.δ (inside X) | P (hf.imageClosure Z)}.Finite := by
    refine hf.finite_on_images (B:=B) hP ?_ hX
    intro Z W _ _ ho
    rwa [pullback_defect,pullback_defect] at ho
  exact (hs.union hp).subset fun _ hZ => hZ.1.elim (fun hz => .inl ⟨hz,hZ.2⟩) (fun hz => .inr ⟨hz,hZ.2⟩)

end
end ZilberPink.Legendre.HeckeExcess.Orbit

/-!
## Two slots outside the prescribed algebraic classes

If a point has at most two unprescribed slots, forgetting them can
hide at most one rank loss. Neither unprescribed slot needs a height
bound. A prescribed algebraic slot can only match an algebraic anchor.
-/

namespace ZilberPink.Legendre.HeckeExcess.Orbit
open Set Coordinates DisjointCusp TriangleCusp ModelObj Factors AffineLine IsogenyHeight
open private orbit orbit_eq orbits card_orbits finite_orbits
  from ZilberPink.ModularOrbits.ConstantFactors
noncomputable section
variable {k l : ℕ} (a : (power l).X)

private def algebraicSources : Finset ℂ := by
  classical
  exact (Finset.univ.filter (fun i => IsAlgebraic ℚ (parameters a i))).image (jInvariant ∘ parameters a)

private theorem sources_algebraic : ∀ z ∈ algebraicSources a, IsAlgebraic ℚ z := by
  classical
  intro z hz
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
  exact invariant_algebraic (Finset.mem_filter.mp hi).2

private theorem allowed_algebraic {u : ℂ} (hu : u ∉ twice) (ha : IsAlgebraic ℚ u) (h : u ∈ allowed a) :
    jInvariant u ∈ cmHeckeOrbits (algebraicSources a) := by
  classical
  rcases h with hc | ⟨i,hi⟩
  · exact .inl (Andre.singular_eq.symm ▸ mem_image_of_mem _ hc)
  have hb := (hi.algebraic_iff (coord_notMem _) hu).mpr ha
  exact .inr ⟨_,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hb⟩),
    (periodMatch_iff_correspondence (coord_notMem _) hu).mp hi⟩

private def prescribed (x : (power k).X) : Set (Fin k) := {i | parameters x i ∈ allowed a}

private theorem residual_two (Y : Subvariety (power k).X) (x : (power k).X)
    (h : {i | parameters x i ∉ allowed a}.ncard ≤ 2) :
    residualLoss (places (prescribed a x)) Y x ≤ 1 := by
  let S := prescribed a x
  let e := places S
  let p := projection e x
  have he (i) : parameters p i = parameters x (e i) := congrFun (projection_values e x) i
  have hi : orbits (parameters p) ⊆ orbits (parameters x) := by
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨e i,show parameters x (e i) ∉ exceptional from (he i) ▸ hi,congrArg orbit (he i).symm⟩
  have hs := ncard_le_ncard hi (finite_orbits _)
  have hlt (i : Fin k) (hn : i ∉ S) : (orbits (parameters p)).ncard < (orbits (parameters x)).ncard := by
    apply ncard_lt_ncard _ (finite_orbits _)
    refine lt_of_le_of_ne hi fun heq => ?_
    have hx : orbit (parameters x i) ∈ orbits (parameters x) := ⟨i,fun hc => hn (.inl hc),rfl⟩
    obtain ⟨j,_,hj⟩ := heq.ge hx
    have hm : PeriodMatch (parameters x (e j)) (parameters x i) := (he j) ▸ orbit_eq.mp hj
    rcases places_mem S j with hc | ⟨t,ht⟩
    · exact hn (.inl (exceptional_of_match hc (coord_notMem _) hm))
    exact hn (.inr ⟨t,Related.trans ht hm⟩)
  obtain ⟨y,hy,hy'⟩ := ((joint k).V.domain_isGreatest Y).1
  have hy₁ := ((joint (Nat.card S)).V.domain_isGreatest (project e Y)).2
    ⟨projection e y,subset_closure ⟨y,hy,rfl⟩,rfl⟩
  have hr := projection_loss e (Y := whole (power k).X) (mem_univ y)
  rw [standard_power_domain origin k,project_full e (places_injective S) (standard_power_domain origin k),
    hy'] at hr
  have hc : Nat.card S + Sᶜ.ncard = k := by
    simpa only [Nat.card_coe_set_eq,Nat.card_fin] using ncard_add_ncard_compl S
  change Sᶜ.ncard ≤ 2 at h
  change residualLoss e Y x ≤ 1
  rw [residualLoss,rank_ordinary,rank_ordinary,←card_orbits,←card_orbits]
  change ((joint k).V.data.a Y - (orbits (parameters x)).ncard) -
    ((joint (Nat.card S)).V.data.a (project e Y) - (orbits (parameters p)).ncard) ≤ 1
  rcases Sᶜ.eq_empty_or_nonempty with hS|⟨i,hi⟩
  · rw [hS,ncard_empty] at hc
    omega
  have ht := hlt i hi
  omega

theorem finite_two_unprescribed_points (Y : Subvariety (power k).X) :
    {x | point x ∈ optima (joint k).V.data.e (inside (Y : Set (power k).X)) ∧
      (∀ i, parameters x i ∈ allowed a → IsAlgebraic ℚ (parameters x i)) ∧
      {i | parameters x i ∉ allowed a}.ncard ≤ 2}.Finite := by
  refine (finite_iUnion fun S : Set (Fin k) =>
    finite_optimal_residual_one_complex (places S) Y (sources_algebraic a)).subset ?_
  rintro x ⟨ho,ha,h⟩
  let S := prescribed a x
  refine mem_iUnion_of_mem S ⟨ho,residual_two a Y x h,fun i => ?_⟩
  exact allowed_algebraic a (coord_notMem _) (ha _ (places_mem S i)) (places_mem S i)

end
end ZilberPink.Legendre.HeckeExcess.Orbit

/-!
## At most one unprescribed algebraic relation

Count only frozen slots with non-CM algebraic values outside
the prescribed classes that match another frozen slot. A set
of at most two such slots allows a single unordered pair.
-/

namespace ZilberPink.Legendre.HeckeExcess.Orbit
open Set Coordinates DisjointCusp TriangleCusp ModelObj Factors AffineLine IsogenyHeight
noncomputable section
variable {k l : ℕ} (a : (power l).X)

/-- Repeated algebraic constants outside CM and the prescribed classes. -/
def repeatedAlgebraic (Z : Subvariety (power k).X) : Set (Fin k) :=
  {i ∈ frozen Z | ∃ j ∈ frozen Z, i ≠ j ∧ ∃ x ∈ (Z : Set (power k).X),
    IsAlgebraic ℚ (parameters x i) ∧ parameters x i ∉ allowed a ∧
      PeriodMatch (parameters x i) (parameters x j)}

/-- Both endpoints of every such pair belong to the set. -/
theorem mem_repeatedAlgebraic_pair {Z : Subvariety (power k).X} {x : (power k).X}
    (hx : x ∈ (Z : Set (power k).X)) {i j : Fin k} (hi : i ∈ frozen Z) (hj : j ∈ frozen Z)
    (hne : i ≠ j) (ha : IsAlgebraic ℚ (parameters x i)) (hn : parameters x i ∉ allowed a)
    (hm : PeriodMatch (parameters x i) (parameters x j)) :
    i ∈ repeatedAlgebraic a Z ∧ j ∈ repeatedAlgebraic a Z := by
  have hg : PeriodMatch (parameters x j) (parameters x i) := Related.symm hm
  have hh : parameters x j ∉ allowed a := by
    rintro (hc|⟨r,hr⟩)
    · exact hn (.inl (exceptional_of_match hc (coord_notMem _) hg))
    exact hn (.inr ⟨r,Related.trans hr hg⟩)
  exact ⟨⟨hi,j,hj,hne,x,hx,ha,hn,hm⟩,
    ⟨hj,i,hi,hne.symm,x,hx,(hm.algebraic_iff (coord_notMem _) (coord_notMem _)).mp ha,hh,hg⟩⟩

private theorem projected_card_le (S : Set (Fin k)) {Z : Subvariety (power k).X} {x : (power k).X}
    (hs : ∀ i ∈ S, parameters x i ∉ allowed a → i ∈ repeatedAlgebraic a Z) :
    {i | parameters (projection (places S) x) i ∉ allowed a}.ncard ≤ (repeatedAlgebraic a Z).ncard := by
  rw [← ncard_image_of_injective _ (places_injective S)]
  apply ncard_mono
  rintro _ ⟨i,hi,rfl⟩
  refine hs _ (places_mem S i) ?_
  have he : parameters (projection (places S) x) i = parameters x (places S i) :=
    congrFun (projection_values (places S) x) i
  exact fun h => hi (he.symm ▸ h)

/-- No restriction on the heights or indices of algebraic constants is
imposed. CM, prescribed classes, transcendental values and singleton
classes do not count toward the two-slot limit. -/
theorem finite_optima_one_algebraic_relation {X : Set (power k).X} (hX : IsClosed X) :
    {Z ∈ optima (joint k).V.data.e (inside X) | (repeatedAlgebraic a Z).ncard ≤ 2}.Finite := by
  let Q := fun (m : ℕ) (y : (power m).X) =>
    (∀ i, parameters y i ∈ allowed a → IsAlgebraic ℚ (parameters y i)) ∧
      {i | parameters y i ∉ allowed a}.ncard ≤ 2
  refine (finite_of_arithmeticSlots hX Q (fun _ Y => finite_two_unprescribed_points a Y)).subset ?_
  rintro Z ⟨hZ,h⟩
  refine ⟨hZ,fun x hx => ?_⟩
  let S := arithmeticSlots Z x
  change Q _ (projection (places S) x)
  constructor
  · intro i _
    rw [show parameters (projection (places S) x) i = parameters x (places S i) from
      congrFun (projection_values (places S) x) i]
    exact algebraic_of_mem_arithmeticSlots (places_mem S i)
  refine (projected_card_le a S ?_).trans h
  intro i hi hn
  obtain ⟨ha,j,hj,hij,hm⟩ := hi.2.resolve_left (fun he => hn (.inl he))
  exact ⟨hi.1,j,hj,hij,x,hx,ha,hn,hm⟩

/-- Test the same condition on image closures for both source and
period optima under a regular pullback. -/
theorem finite_pullback_optima_one_algebraic_relation {B : ModelObj} {f : B.X → (power k).X}
    (hf : B.M.RegularInCharts (power k).M f) {X : Set B.X} (hX : IsClosed X) :
    {Z ∈ optima ((joint k).V.pullback hf).data.e (inside X) ∪
      optima ((joint k).V.pullback hf).data.δ (inside X) |
        (repeatedAlgebraic a (hf.imageClosure Z)).ncard ≤ 2}.Finite :=
  finite_selected_pullbacks hf _ (fun Y => finite_optima_one_algebraic_relation a Y.isClosed) hX

end
end ZilberPink.Legendre.HeckeExcess.Orbit
