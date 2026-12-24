import ZilberPink.Geometric.Spread
import ZilberPink.ModularOrbits.Theorem
import ZilberPink.ModularCurves.Projections
import ZilberPink.ABYDimension
import ZilberPink.ModularIndices.Strata
import ZilberPink.Geometric.Families

/-!
# Persistent modular correspondences

Bound the minimum index of relations holding on a whole optimal
member. The moving slots obey such a bound uniformly on each
closed input. Bounded index outside CM and prescribed classes
implies finiteness of ordinary optima.
-/

/-!
## Bounding only the isogenies outside prescribed classes

In a Legendre power, allow all CM coordinates and finitely many prescribed
isogeny classes. We bound only relations between distinct slots outside
these classes that hold on an entire optimal subvariety.
-/

namespace ZilberPink.Legendre.HeckeExcess.Orbit
open Set Coordinates DisjointCusp TriangleCusp ModelObj Factors AffineLine IsogenyHeight
open private orbit orbit_eq orbits finite_orbits mem_orbits point_rank base_eq orbits_augmented from ZilberPink.ModularOrbits.ConstantFactors
open private TranscendentalAnchor.fiber TranscendentalAnchor.finite_fiber from ZilberPink.ModularOrbits.Cusp
noncomputable section

variable {k l : ℕ} (a : (power l).X)

/-- Test a pair of distinct slots only if they match throughout the
member and the first slot takes some value outside the prescribed classes
and CM. No index bound is imposed on accidental matches at specializations. -/
def FreeIndexLe (N : ℕ) (Z : Subvariety (power k).X) : Prop :=
  ∀ i j : Fin k, i ≠ j → (∃ x ∈ (Z : Set (power k).X), parameters x i ∉ allowed a) →
    (∀ x ∈ (Z : Set (power k).X), PeriodMatch (parameters x i) (parameters x j)) →
    ∀ x ∈ (Z : Set (power k).X), matchIndex (parameters x i) (parameters x j) ≤ N

private def level (i j : Fin k) (n : ℕ) : Set (power k).X :=
  {x | CM.Correspondence n (jInvariant (parameters x i)) (jInvariant (parameters x j))}

private theorem level_closed (i j : Fin k) {n : ℕ} (hn : 0 < n) : IsClosed (level i j n) := by
  have h := (ModularValuation.closed_correspondence i j n hn).preimage (regular_invariants k).continuous
  simp only [preimage_setOf_eq,invariants,Function.comp_apply,ModularValuation.tupleJ_into] at h
  exact h

private theorem countable_allowed : {v : Space twice | coord v ∈ allowed a}.Countable := by
  have h (i : Fin l) (n : ℕ) : (TranscendentalAnchor.fiber (parameters a i) (n+1)).Countable :=
    (TranscendentalAnchor.finite_fiber (coord_notMem _) (Nat.succ_pos n)).countable
  refine ((countable_exceptional.union (countable_iUnion fun i => countable_iUnion (h i))).preimage
    coord_injective).mono ?_
  rintro v (hv|⟨i,hi⟩)
  · exact .inl hv
  obtain ⟨n,hn,hc⟩ := (periodMatch_iff_correspondence (coord_notMem _) (coord_notMem v)).mp hi
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact .inr (mem_iUnion₂.mpr ⟨i,m,coord_notMem v,hc⟩)

/-- Choose a point avoiding every proper fixed-value or fixed-level test. -/
private theorem generic_tests (Z : Subvariety (power k).X) :
    ∃ x ∈ (Z : Set (power k).X),
      (∀ i, parameters x i ∈ allowed a → ∀ y ∈ (Z : Set (power k).X), parameters y i = parameters x i) ∧
      ∀ i j n, 0 < n → x ∈ level i j n → (Z : Set (power k).X) ⊆ level i j n := by
  let f := origin.slot line k
  let C := (⋃ i, (fun v : Space twice => f i ⁻¹' {v}) '' {v | coord v ∈ allowed a}) ∪
    ⋃ i, ⋃ j, range (fun n : ℕ => level (k:=k) i j (n+1))
  have hc : C.Countable := (countable_iUnion fun i => (countable_allowed a).image _).union
    (countable_iUnion fun _ => countable_iUnion fun _ => countable_range _)
  have hd : ∀ E ∈ C, IsClosed E := by
    rintro E (he|he)
    · obtain ⟨i,v,_,rfl⟩ := mem_iUnion.mp he
      exact isClosed_singleton.preimage (origin.slot_regular line k i).continuous
    obtain ⟨i,j,n,rfl⟩ := mem_iUnion₂.mp he
    exact level_closed i j (Nat.succ_pos n)
  let D := {E ∈ C | ¬ (Z : Set (power k).X) ⊆ E}
  letI := (power k).M.locallyCompactSpace_points
  obtain ⟨x,hx,hh⟩ := (power k).M.exists_avoiding_countable Z
    (hc.mono (show D ⊆ C from fun _ h => h.1)) (fun E h => ⟨hd E h.1,h.2⟩)
  have he {E} (hE : E ∈ C) (hy : x ∈ E) : (Z : Set (power k).X) ⊆ E :=
    Classical.byContradiction fun hn => hh ⟨E,⟨hE,hn⟩,hy⟩
  refine ⟨x,hx,fun i hi y hy => ?_,fun i j n hn h => ?_⟩
  · have ht : f i ⁻¹' {f i x} ∈ C := .inl (mem_iUnion.mpr ⟨i,f i x,hi,rfl⟩)
    exact congrArg coord (he ht rfl hy)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact he (.inr (mem_iUnion₂.mpr ⟨i,j,m,rfl⟩)) h

/-- A single sufficiently general point tests every cutoff. Unmatched
pairs have index zero. Positive indices can decrease at specializations. -/
theorem exists_free_index_test (Z : Subvariety (power k).X) :
    ∃ x ∈ (Z : Set (power k).X), ∀ N, FreeIndexLe a N Z ↔
      ∀ i j, i ≠ j → parameters x i ∉ allowed a → matchIndex (parameters x i) (parameters x j) ≤ N := by
  obtain ⟨x,hx,hf,hg⟩ := generic_tests a Z
  refine ⟨x,hx,fun N => ⟨?_,?_⟩⟩
  · intro h i j hij hi
    rcases Nat.eq_zero_or_pos (matchIndex (parameters x i) (parameters x j)) with he|hp
    · rw [he]; exact Nat.zero_le _
    have hm := (matchIndex_pos_iff (coord_notMem _) (coord_notMem _)).mp hp
    have ht := hg i j _ hp (matchIndex_spec (coord_notMem _) (coord_notMem _) hm).2
    exact h i j hij ⟨x,hx,hi⟩ (fun z hz =>
      (periodMatch_iff_correspondence (coord_notMem _) (coord_notMem _)).mpr ⟨_,hp,ht hz⟩) x hx
  rintro h i j hij ⟨z,hz,hn⟩ hm y hy
  have hi : parameters x i ∉ allowed a := fun ht => hn ((hf i ht z hz).symm ▸ ht)
  obtain ⟨hp,hc⟩ := matchIndex_spec (coord_notMem _) (coord_notMem _) (hm x hx)
  exact (show matchIndex (parameters y i) (parameters y j) ≤ matchIndex (parameters x i) (parameters x j)
    from Nat.sInf_le ⟨hp,hg i j _ hp hc hy⟩).trans (h i j hij hi)

private def walls (N : ℕ) (T : Set (Fin k × Fin k)) : Set (power k).X :=
  ⋂ p ∈ T, ⋃ n ∈ Icc 1 N, level p.1 p.2 n

private theorem walls_closed (N : ℕ) (T : Set (Fin k × Fin k)) : IsClosed (walls N T) :=
  isClosed_iInter fun _ => isClosed_iInter fun _ =>
    (finite_Icc 1 N).isClosed_biUnion fun _ hn => level_closed _ _ hn.1

private def separated (S : Set (Fin k)) (x : (power k).X) : Prop :=
  ∀ i ∉ S, parameters x i ∉ allowed a ∧ ∀ j ∈ S, ¬PeriodMatch (parameters x j) (parameters x i)

/-- Compare rank increments after forgetting independent extra classes.
Each extra class can merge with another, but cannot split on the locus
where its relations persist. -/
private theorem rank_bound {S : Set (Fin k)} {Y Z : Subvariety (power k).X} {x : (power k).X}
    (hx : x ∈ (Z : Set (power k).X)) (hS : separated a S x)
    (hm : ∀ i ∉ S, ∀ j ∉ S, PeriodMatch (parameters x i) (parameters x j) →
      ∀ y ∈ (Y : Set (power k).X), PeriodMatch (parameters y i) (parameters y j)) :
    (system a k).data.a Y + (system a (Nat.card ↥S)).pointOrbitRank (projection (places S) x) ≤
      (system a (Nat.card ↥S)).data.a (project (places S) Y) + (system a k).data.a Z := by
  classical
  obtain ⟨y,hy,he⟩ := ((system a k).domain_isGreatest Y).1
  let r := places S
  let u := projection r x
  let v := projection r y
  let A := orbits (parameters a)
  let F := A ∪ orbits (parameters u)
  let R := fun z : (power k).X => (orbit ∘ parameters z) '' Sᶜ
  have hR (z) : (R z).Finite := (toFinite _).image _
  have hxo {i : Fin k} (hi : i ∉ S) : parameters x i ∉ exceptional := fun ht => (hS i hi).1 (.inl ht)
  have hd : Disjoint F (R x) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ hf ⟨i,hi,rfl⟩
    rcases hf with ha | ⟨j,_,hj⟩
    · exact (hS i hi).1 ((mem_orbits a (coord_notMem _) (hxo hi)).mp ha)
    have hu : parameters u j = parameters x (r j) := congrFun (projection_values r x) j
    exact (hS i hi).2 (r j) (places_mem S j) (hu ▸ orbit_eq.mp hj)
  have hl : (F.ncard:ℤ) + (R x).ncard ≤ (system a k).data.a Z := by
    have hr : F ∪ R x ⊆ A ∪ orbits (parameters x) := by
      rintro _ ((ha|⟨j,hj,rfl⟩)|⟨i,hi,rfl⟩)
      · exact .inl ha
      · have hu : parameters u j = parameters x (r j) := congrFun (projection_values r x) j
        exact .inr ⟨r j,show parameters x (r j) ∉ exceptional from hu ▸ hj,congrArg orbit hu.symm⟩
      exact .inr ⟨i,hxo hi,rfl⟩
    have hb := ncard_le_ncard hr ((finite_orbits _).union (finite_orbits _))
    rw [ncard_union_eq hd ((finite_orbits _).union (finite_orbits _)) (hR _)] at hb
    have hu := ((system a k).domain_isGreatest Z).2 ⟨x,hx,rfl⟩
    rw [point_rank,orbits_augmented] at hu
    exact (Int.ofNat_le.mpr hb).trans hu
  have hr : (R y).ncard ≤ (R x).ncard := by
    let f := fun p => if h : p ∈ R x then orbit (parameters y h.choose) else ∅
    have hf : R y ⊆ f '' R x := by
      rintro _ ⟨i,hi,rfl⟩
      have ht : orbit (parameters x i) ∈ R x := ⟨i,hi,rfl⟩
      refine ⟨_,ht,?_⟩
      simp only [f,dif_pos ht,Function.comp_apply]
      exact orbit_eq.mpr (hm _ ht.choose_spec.1 _ hi (orbit_eq.mp ht.choose_spec.2) y hy)
    exact (ncard_le_ncard hf ((hR x).image _)).trans (ncard_image_le (hR x))
  have hu : A ∪ orbits (parameters y) ⊆ (A ∪ orbits (parameters v)) ∪ R y := by
    rintro _ (ht | ⟨i,hi,rfl⟩)
    · exact .inl (.inl ht)
    by_cases h' : i ∈ S
    · obtain ⟨j,rfl⟩ := exists_place h'
      have hj : parameters v j = parameters y (r j) := congrFun (projection_values r y) j
      exact .inl (.inr ⟨j,show parameters v j ∉ exceptional from hj.symm ▸ hi,congrArg orbit hj⟩)
    exact .inr ⟨i,h',rfl⟩
  have hh := (ncard_le_ncard hu (((finite_orbits _).union (finite_orbits _)).union (hR y))).trans
    (ncard_union_le ..)
  have hv := ((system a (Nat.card ↥S)).domain_isGreatest (project r Y)).2
    ⟨v,subset_closure ⟨y,hy,rfl⟩,rfl⟩
  rw [←he,point_rank,orbits_augmented,point_rank,orbits_augmented]
  rw [point_rank,orbits_augmented] at hv
  unfold F u r at hl
  unfold A at hh hl
  unfold r at hv
  omega

private def projectsInto (S : Set (Fin k)) (N : ℕ)
    (Q : Subvariety (power (Nat.card ↥S)).X → Prop) (Z : Subvariety (power k).X) : Prop :=
  Q (project (places S) Z) ∧ ∃ x ∈ (Z : Set (power k).X),
    project (places S) Z = point (projection (places S) x) ∧ separated a S x ∧
    ∀ i ∉ S, ∀ j ∉ S, i ≠ j → PeriodMatch (parameters x i) (parameters x j) →
      ∃ n ∈ Icc 1 N, (Z : Set (power k).X) ⊆ level i j n

/-- Restrict to the finitely many closed match patterns before
forgetting the extra slots. The image-optimality argument uses
Noetherian induction on the exceptional sets of the projection. -/
private theorem finite_over_projection (S : Set (Fin k)) (N : ℕ)
    (Q : Subvariety (power (Nat.card ↥S)).X → Prop)
    (hQ : ∀ Y : Subvariety (power (Nat.card ↥S)).X,
      {Z ∈ optima (system a (Nat.card ↥S)).data.e (inside (Y : Set _)) | Q Z}.Finite)
    {X : Set (power k).X} (hX : IsClosed X) :
    {Z ∈ optima (joint k).V.data.e (inside X) | projectsInto a S N Q Z}.Finite := by
  let r := places S
  let U := system a (Nat.card ↥S)
  let f := projection_regular r
  have h (T : Set (Fin k × Fin k)) := Variation.finite_selected_pullback U f Q hQ (hX.inter (walls_closed N T))
  apply (finite_iUnion h).subset
  rintro Z ⟨ho,hq,x,hx,hp,hs,hb⟩
  let T := {p : Fin k × Fin k |
    p.1 ∉ S ∧ p.2 ∉ S ∧ p.1 ≠ p.2 ∧ PeriodMatch (parameters x p.1) (parameters x p.2)}
  have hZ : (Z : Set (power k).X) ⊆ walls N T := by
    intro y hy
    refine mem_iInter₂.mpr ?_
    rintro ⟨i,j⟩ ⟨hi,hj,hij,hm⟩
    obtain ⟨n,hn,he⟩ := hb i hi j hj hij hm
    exact mem_iUnion₂.mpr ⟨n,hn,he hy⟩
  refine mem_iUnion_of_mem T ⟨⟨subset_inter ho.1 hZ,fun Y hY hl => ?_⟩,hq⟩
  have ht := (optimal a ho).2 Y (hY.trans inter_subset_left) hl
  have hr := rank_bound a (Y:=Y) hx hs (by
    intro i hi j hj hm y hy
    by_cases hij : i = j
    · subst j; exact Related.refl _
    obtain ⟨n,hn,hc⟩ := mem_iUnion₂.mp (mem_iInter₂.mp (hY hy).2 (i,j) ⟨hi,hj,hij,hm⟩)
    exact (periodMatch_iff_correspondence (coord_notMem _) (coord_notMem _)).mpr ⟨n,hn.1,hc⟩)
  have he (R) : (U.pullback f).data.a R = U.data.a (project r R) :=
    (U.pullback_ranks f (TriangleCusp.power _).smooth R).2
  change project r Z = point (projection r x) at hp
  change (system a k).data.a Y + U.pointOrbitRank (projection r x) ≤ U.data.a (project r Y) + _ at hr
  simp only [Variation.source_defect_sdim] at ht ⊢
  rw [he Z,he Y,hp,U.domain_point]
  omega

private theorem project_constant (S : Set (Fin k)) {Z : Subvariety (power k).X} {x : (power k).X}
    (hx : x ∈ (Z : Set (power k).X)) (hf : ∀ i ∈ S, ∀ z ∈ (Z : Set (power k).X), parameters z i = parameters x i) :
    project (places S) Z = point (projection (places S) x) := by
  let r := places S
  have hh (z) (hz : z ∈ (Z : Set (power k).X)) : projection r z = projection r x := by
    apply parameters_injective
    rw [show parameters (projection r z) = parameters z ∘ r from projection_values r z,
      show parameters (projection r x) = parameters x ∘ r from projection_values r x]
    exact funext fun i => hf _ (places_mem S i) z hz
  exact le_antisymm (closure_minimal (image_subset_iff.mpr hh) isClosed_singleton)
    (singleton_subset_iff.mpr (subset_closure ⟨x,hx,rfl⟩))

/-- Finiteness in any closed input when only the new relations between
distinct slots outside the prescribed classes have bounded index.
The tuple of anchors is arbitrary and may have transcendental entries. -/
theorem finite_optima_free_index {X : Set (power k).X} (hX : IsClosed X) (N : ℕ) :
    {Z ∈ optima (joint k).V.data.e (inside X) | FreeIndexLe a N Z}.Finite := by
  apply (finite_iUnion fun S : Set (Fin k) => finite_over_projection a S N
    (fun R => (system a _).data.e R = baseRank a) (fun Y => finite_optima_floor a Y.isClosed) hX).subset
  rintro Z ⟨ho,h⟩
  obtain ⟨x,hx,hf,hg⟩ := generic_tests a Z
  let S := {i | parameters x i ∈ allowed a}
  have he := project_constant S hx hf
  refine mem_iUnion_of_mem S ⟨ho,?_,x,hx,he,?_,?_⟩
  · change (system a (Nat.card ↥S)).data.e (project (places S) Z) = baseRank a
    rw [he,Variation.source_defect_point]
    apply point_of_allowed
    intro i
    rw [show parameters (projection (places S) x) i = parameters x (places S i) from
      congrFun (projection_values _ x) i]
    exact places_mem S i
  · refine fun i hi => ⟨hi,fun j hj hm => hi ?_⟩
    rcases hj with hj|⟨u,hu⟩
    · exact .inl (exceptional_of_match hj (coord_notMem _) hm)
    exact .inr ⟨u,Related.trans hu hm⟩
  intro i hi j _ hij hm
  obtain ⟨hn,hc⟩ := matchIndex_spec (coord_notMem _) (coord_notMem _) hm
  have ht := hg i j _ hn hc
  have hu := h i j hij ⟨x,hx,hi⟩ (fun z hz =>
    (periodMatch_iff_correspondence (coord_notMem _) (coord_notMem _)).mpr ⟨_,hn,ht hz⟩) x hx
  exact ⟨_,⟨hn,hu⟩,ht⟩

/-- For a regular pullback, test the indices on the closure of the image. -/
theorem finite_pullback_optima_free_index {B : ModelObj} {f : B.X → (power k).X}
    (hf : B.M.RegularInCharts (power k).M f) {X : Set B.X} (hX : IsClosed X) (N : ℕ) :
    {Z ∈ optima ((joint k).V.pullback hf).data.e (inside X) | FreeIndexLe a N (hf.imageClosure Z)}.Finite :=
  Variation.finite_selected_pullback (joint k).V hf _ (fun Y => finite_optima_free_index a Y.isClosed N) hX

end
end ZilberPink.Legendre.HeckeExcess.Orbit

namespace ZilberPink.Legendre.HeckeExcess.Orbit
open Set Coordinates DisjointCusp TriangleCusp ModelObj Factors AffineLine IsogenyHeight

open private orbit_eq from ZilberPink.ModularOrbits.ConstantFactors
noncomputable section
variable {k : ℕ} {W Y : Subvariety (power k).X}

def MovingIndexLe (N : ℕ) (Z : Subvariety (power k).X) : Prop :=
  ∀ i j : Fin k, i ∉ frozen Z → j ∉ frozen Z →
    (∀ x ∈ (Z : Set (power k).X), PeriodMatch (parameters x i) (parameters x j)) →
    ∀ x ∈ (Z : Set (power k).X), matchIndex (parameters x i) (parameters x j) ≤ N

private theorem rank_pair_ne_two (i j : Fin k)
    (hm : ∀ x ∈ (W : Set (power k).X), PeriodMatch (parameters x i) (parameters x j)) :
    (joint 2).V.data.a (project ![i,j] W) ≠ 2 := by
  intro hr
  obtain ⟨x,hx,_,ht⟩ := generic_tests (Classical.arbitrary (power 0).X) W
  obtain ⟨n,hn,hc⟩ := (periodMatch_iff_correspondence (coord_notMem _) (coord_notMem _)).mp (hm x hx)
  have hv : (project ![i,j] W : Set (power 2).X) ⊆ level 0 1 n := by
    refine closure_minimal ?_ (level_closed 0 1 hn)
    rintro _ ⟨z,hz,rfl⟩
    change CM.Correspondence n (jInvariant (parameters (projection ![i,j] z) 0))
      (jInvariant (parameters (projection ![i,j] z) 1))
    rw [show parameters (projection ![i,j] z) = parameters z ∘ ![i,j] from projection_values _ _]
    exact ht i j n hn hc hz
  obtain ⟨y,hy,hf⟩ := free_of_full (k:=2) hr
  exact hf.2 0 1 (by decide)
    ((periodMatch_iff_correspondence (coord_notMem _) (coord_notMem _)).mpr ⟨n,hn,hv hy⟩)

/-- A persistent relation of two moving coordinates persists on the larger
input if its projection has the same orbit dimension. -/
theorem match_of_pair_rank {i j : Fin k} (hw : W ≤ Y) (hi : i ∉ frozen W) (hj : j ∉ frozen W)
    (hr : (joint 2).V.data.a (project ![i,j] W) = (joint 2).V.data.a (project ![i,j] Y))
    (hm : ∀ x ∈ (W : Set (power k).X), PeriodMatch (parameters x i) (parameters x j)) :
    ∀ y ∈ (Y : Set (power k).X), PeriodMatch (parameters y i) (parameters y j) := by
  obtain ⟨x,hx,hf,ht⟩ := generic_tests (Classical.arbitrary (power 0).X) Y
  have hc {p : Fin k} (hp : p ∉ frozen W) : parameters x p ∉ exceptional :=
    fun hh => hp (frozen_anti hw ⟨_,hf p (.inl hh)⟩)
  have h : PeriodMatch (parameters x i) (parameters x j) := by
    by_contra hn
    have he : Free (parameters x ∘ ![i,j]) := by
      refine ⟨fun p => ?_,fun p q hpq => ?_⟩
      · fin_cases p
        · exact hc hi
        · exact hc hj
      fin_cases p <;> fin_cases q
      · exact (hpq rfl).elim
      · exact hn
      · exact fun hq => hn (orbit_eq.mp (orbit_eq.mpr hq).symm)
      · exact (hpq rfl).elim
    exact rank_pair_ne_two i j hm (hr.trans (select_full Y (origin.slot_regular line k) ![i,j] ⟨x,hx,he⟩))
  obtain ⟨n,hn,hm'⟩ := (periodMatch_iff_correspondence (coord_notMem _) (coord_notMem _)).mp h
  exact fun y hy => (periodMatch_iff_correspondence (coord_notMem _) (coord_notMem _)).mpr
    ⟨n,hn,ht i j n hn hm' hy⟩
/-- All persistent relations on one irreducible input have bounded minimum
index, including at points where new relations appear. -/
theorem persistent_index_bound (Z : Subvariety (power k).X) :
    ∃ N, ∀ i j : Fin k,
      (∀ x ∈ (Z : Set (power k).X), PeriodMatch (parameters x i) (parameters x j)) →
      ∀ x ∈ (Z : Set (power k).X), matchIndex (parameters x i) (parameters x j) ≤ N := by
  obtain ⟨x,hx,_,hg⟩ := generic_tests (Classical.arbitrary (power 0).X) Z
  let n (u : Fin k × Fin k) := matchIndex (parameters x u.1) (parameters x u.2)
  obtain ⟨N,hN⟩ := (finite_range n).bddAbove
  refine ⟨N,fun i j hm y hy => ?_⟩
  obtain ⟨hp,hc⟩ := matchIndex_spec (coord_notMem _) (coord_notMem _) (hm x hx)
  exact (show matchIndex (parameters y i) (parameters y j) ≤ n (i,j)
    from Nat.sInf_le ⟨hp,hg i j _ hp hc hy⟩).trans (hN (mem_range_self (i,j)))

end
end ZilberPink.Legendre.HeckeExcess.Orbit

namespace ZilberPink.Legendre.HeckeExcess.Orbit
open Set Coordinates DisjointCusp TriangleCusp ModelObj TopologicalSpace
noncomputable section

variable {B : ModelObj} {k : ℕ} {f : B.X → (power k).X}
  (hf : B.M.RegularInCharts (power k).M f)

private theorem stratified_bound (d : Subvariety B.X → ℤ)
    (P : Subvariety B.X → ℕ → Prop) (hP : ∀ W, Monotone (P W))
    (hh : ∀ Y : Subvariety B.X, ∃ O, IsOpen O ∧ ((Y : Set B.X) ∩ O).Nonempty ∧
      ∃ N, ∀ W ∈ optima d (inside (Y : Set B.X)), ((W : Set B.X) ∩ O).Nonempty → P W N)
    {C : Set B.X} (hc : IsClosed C) : ∃ N, ∀ W ∈ optima d (inside C), P W N := by
  classical
  letI := B.M.noetherian
  letI : WellFoundedLT (Subvariety B.X) :=
    StrictMono.wellFoundedLT (f := fun Z : Subvariety B.X => (⟨Z,Z.isClosed⟩ : Closeds B.X))
      (fun _ _ h => h)
  have collect {D : Set B.X} (hd : IsClosed D)
      (hr : ∀ T ∈ maximalMembers (inside D), ∃ N, ∀ W ∈ optima d (inside (T : Set B.X)), P W N) :
      ∃ N, ∀ W ∈ optima d (inside D), P W N := by
    let J := ↥(maximalMembers (inside D))
    letI : Finite J := (finite_maximalMembers_inside hd).to_subtype
    choose n hn using fun j : J => hr j.val j.property
    obtain ⟨N,hN⟩ := (finite_range n).bddAbove
    refine ⟨N,fun W hW => ?_⟩
    obtain ⟨T,hT,hw⟩ := exists_maximal_inside hd hW.1
    let j : J := ⟨T,hT⟩
    exact hP W (hN (mem_range_self j)) (hn j W (optimal_restrict hW hw hT.1))
  apply collect hc
  suffices ∀ Y : Subvariety B.X, ∃ N, ∀ W ∈ optima d (inside (Y : Set B.X)), P W N from fun T _ => this T
  intro Y
  induction Y using (wellFounded_lt (α := Subvariety B.X)).induction with
  | h Y ih =>
    obtain ⟨O,ho,⟨x,hx,hxo⟩,N,hN⟩ := hh Y
    let D := (Y : Set B.X) ∩ Oᶜ
    have hl : D ⊂ (Y : Set B.X) := lt_of_le_of_ne inter_subset_left fun he => (he.ge hx).2 hxo
    obtain ⟨M,hM⟩ := collect (Y.isClosed.inter ho.isClosed_compl) fun T hT =>
      ih T ((show (T : Set B.X) ⊆ D from hT.1).trans_lt hl)
    refine ⟨max N M,fun W hW => ?_⟩
    by_cases hw : ((W : Set B.X) ∩ O).Nonempty
    · exact hP W (le_max_left _ _) (hN W hW hw)
    have ht : (W : Set B.X) ⊆ D := fun y hy => ⟨hW.1 hy,fun hy' => hw ⟨y,hy,hy'⟩⟩
    exact hP W (le_max_right _ _) (hM W (optimal_restrict hW ht hl.le))

theorem weak_moving_index_bound {C : Set B.X} (hc : IsClosed C) :
    ∃ N, ∀ W ∈ optima (HorizontalDimension.weakDefect (B:=B) ((joint k).V.pullback hf)) (inside C), MovingIndexLe N (hf.imageClosure W) := by
  classical
  let d := HorizontalDimension.weakDefect (B:=B) ((joint k).V.pullback hf)
  have h (S : Set (Fin k)) : ∃ N, ∀ W ∈ optima d (inside C),
      frozen (hf.imageClosure W) = S → MovingIndexLe N (hf.imageClosure W) := by
    refine stratified_bound d (fun W N => frozen (hf.imageClosure W) = S →
      MovingIndexLe N (hf.imageClosure W)) ?_ ?_ hc
    · intro W n m hn ht hs i j hi hj he x hx
      exact (ht hs i j hi hj he x hx).trans hn
    intro Y
    obtain ⟨O,ho,hne,hg⟩ := moving_rank_stratum hf Y S
    obtain ⟨N,hN⟩ := persistent_index_bound (hf.imageClosure Y)
    refine ⟨O,ho,hne,N,fun W hW hO he i j hi hj hm x hx => ?_⟩
    have hle : hf.imageClosure W ≤ hf.imageClosure Y := closure_mono (image_mono hW.1)
    have ha := hg W hW hO he
    have hu : ∀ r, ![i,j] r ∉ S := by
      rw [← he]
      intro r
      fin_cases r
      · exact hi
      · exact hj
    exact hN i j (match_of_pair_rank hle hi hj (project_rank_eq_of_moving S ![i,j] hu hle ha) hm) x (hle hx)
  choose n hn using h
  obtain ⟨N,hN⟩ := (finite_range n).bddAbove
  exact ⟨N,fun W hW i j hi hj hm x hx =>
    (hn _ W hW rfl i j hi hj hm x hx).trans (hN (mem_range_self _))⟩

/-- A single bound works on all source optima of this closed input.
Pairs of constant coordinates are excluded. -/
theorem moving_index_bound {C : Set B.X} (hc : IsClosed C) :
    ∃ N, ∀ W ∈ optima ((joint k).V.pullback hf).data.e (inside C), MovingIndexLe N (hf.imageClosure W) := by
  obtain ⟨N,hN⟩ := weak_moving_index_bound hf hc
  exact ⟨N,fun W hW => hN W (HorizontalDimension.source_optima_subset_weak (B:=B) _ _ hW)⟩

end
end ZilberPink.Legendre.HeckeExcess.Orbit
