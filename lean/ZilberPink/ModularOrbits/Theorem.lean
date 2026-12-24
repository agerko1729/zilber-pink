import ZilberPink.GenericSliceWitnesses
import ZilberPink.ModularOrbits.Anchors
import ZilberPink.ModularOrbits.ConstantFactors

/-!
# Density of CM and prescribed Hecke orbits

Adjoining the prescribed constants makes every tuple in the orbits
have the minimum possible defect. The projection argument for
André–Oort now applies to the varying coordinates.
-/

namespace ZilberPink.Legendre.HeckeExcess.Orbit

open Set Coordinates DisjointCusp TriangleCusp ModelObj Factors AffineLine
noncomputable section
variable {k l n : ℕ} {a : (power l).X} {Y : Subvariety (power k).X}

def DensePoints (a : (power l).X) (Y : Subvariety (power k).X) : Prop :=
  closure ((Y : Set (power k).X) ∩ points a k) = (Y : Set (power k).X)

theorem DensePoints.projection (h : DensePoints a Y) (e : Fin n → Fin k) :
    DensePoints a (project e Y) := by
  let D := closure ((project e Y : Set (power n).X) ∩ points a n)
  refine subset_antisymm (closure_minimal inter_subset_left (project e Y).isClosed)
    (closure_minimal (image_subset_iff.mpr ?_) isClosed_closure)
  change (Y : Set (power k).X) ⊆ DisjointCusp.projection e ⁻¹' D
  rw [←h]
  apply closure_minimal _ (isClosed_closure.preimage (projection_regular e).continuous)
  rintro x ⟨hx,hp⟩
  refine subset_closure ⟨subset_closure ⟨x,hx,rfl⟩,fun i => ?_⟩
  rw [show parameters (DisjointCusp.projection e x) i = parameters x (e i) from congrFun (projection_values e x) i]
  exact hp (e i)

theorem Special.dense (h : Special a Y) : DensePoints a Y := by
  let m := Nat.card ↥(frozen Y)ᶜ
  let H := {x ∈ (moving Y : Set (power m).X) | ∀ i, parameters x i ∈ exceptional}
  have hd : closure H = (moving Y : Set (power m).X) :=
    standard_power_dense_CM origin m _ ((special_iff _).mpr h.1)
  refine subset_antisymm (closure_minimal inter_subset_left Y.isClosed)
    ((projection_regular (places (frozen Y)ᶜ)).subset_closed_of_dense_image Y (H := H)
      (fun _ hx => hx.1) hd.ge isClosed_closure ?_)
  rintro x ⟨hx,hh⟩
  refine subset_closure ⟨hx,fun i => ?_⟩
  by_cases hi : i ∈ frozen Y
  · exact h.2 _ hx _ hi
  obtain ⟨j,rfl⟩ := exists_place (S := (frozen Y)ᶜ) hi
  have hj : parameters (projection (places (frozen Y)ᶜ) x) j = parameters x (places (frozen Y)ᶜ j) :=
    congrFun (projection_values _ x) j
  exact .inl (hj ▸ hh.2 j)

open MvPolynomial in
private theorem dominant (a : (power l).X) (hy : (joint k).V.data.a Y = k)
    (hd : 0 < (joint k).V.data.e Y) (S : Set (Fin k))
    (hs : project (places S) Y = whole (power (Nat.card S)).X) :
    ∃ D : Set (power k).X, IsClosed D ∧ ¬ (Y : Set (power k).X) ⊆ D ∧
      ∀ Z ≤ Y, frozen Z = S → Special a Z → (Z : Set (power k).X) ⊆ D := by
  rw [Variation.source_defect_sdim,hy] at hd
  obtain ⟨p,hp,hY⟩ := exists_j_relation (origin.slot_regular line k) (Y := Y) (sub_pos.mp hd)
  let m := Nat.card (Sᶜ : Set (Fin k))
  let e := places Sᶜ
  let M := restrictTotalDegree (Fin m) ℂ p.totalDegree
  obtain ⟨D,hD,hn,h⟩ := uniform_bound (project_full e (places_injective Sᶜ) hy) M
  obtain ⟨q,hq,hbad⟩ := slice_bad S hp
  have hne : ¬ (project (places S) Y : Set (power (Nat.card S)).X) ⊆ {z | eval (Invariants z) q = 0} := by
    rw [hs]
    intro he
    apply hq
    refine MvPolynomial.funext fun u => ?_
    obtain ⟨x,rfl⟩ := surjective_invariants _ u
    exact (he (mem_univ x)).trans (map_zero _).symm
  obtain ⟨hc,hr⟩ := bounds_join (pull_proper e hD hn) (pull_proper _ (closed_test _) hne)
  refine ⟨_,hc,hr,fun Z hz hS he x hx => ?_⟩
  let f := slice Sᶜ (Invariants x) p
  by_cases hb : f = 0
  · right
    change eval (Invariants (DisjointCusp.projection (places S) x)) q = 0
    rw [project_invariants]
    exact hbad _ hb
  left
  have hm : f ∈ M := (mem_restrictTotalDegree _ _ _).mpr (degree_slice _ _ _)
  have ht : Relation f (project e Z) := project_relation (fun y hy => hY y (hz hy)) hx hS.ge
  have he' : (joint m).V.data.e (project e Z) = 0 := by subst S; exact he.1
  exact h _ (project_moves hS.le) he' f hm hb ht (subset_closure ⟨x,hx,rfl⟩)

def FinitePoints (a : (power l).X) : Prop :=
  ∀ (k : ℕ) (Y : Subvariety (power k).X),
    {x | point x ∈ optima (joint k).V.data.e (inside (Y : Set (power k).X)) ∧ x ∈ points a k}.Finite

theorem finite_points (a : (power l).X) : FinitePoints a := by
  classical
  intro k Y
  let C := Finset.univ.image (parameters a)
  have hc : ∀ t ∈ C, t ∉ twice := by
    intro t ht
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
    exact coord_notMem _
  refine (finite_complex_orbits Y hc).subset fun x hx => ⟨hx.1,fun i => ?_⟩
  rcases hx.2 i with hi | ⟨j,hj⟩
  · exact .inl hi
  exact .inr ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ j),hj⟩

private theorem finite_system_points {A : Set (power k).X} (hA : IsClosed A) :
    {x | point x ∈ optima (system a k).data.e (inside A) ∧ x ∈ points a k}.Finite := by
  have hf (W : Subvariety (power (k+l)).X) :
      {x ∈ points a (k+l) | point x ∈ optima (joint (k+l)).V.data.e (inside (W : Set (power (k+l)).X))}.Finite :=
    (finite_points a _ W).subset fun _ hx => ⟨hx.2,hx.1⟩
  refine ((regular a k).finite_optimal_points_over (joint (k+l)).V hf hA).subset fun x hx => ⟨?_,hx.1⟩
  intro i
  rw [adjoin_values]
  induction i using Fin.addCases with
  | left j => rw [value_left]; exact hx.2 j
  | right j => rw [value_right]; exact .inr ⟨j,Related.refl _⟩

private theorem dense_varying (hv : Varying Y) (hd : DensePoints a Y) : (joint k).V.data.e Y = 0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hy : (joint k).V.data.a Y = k
    swap
    · obtain ⟨m,hm,e,hr,he,hp⟩ := HeckeDivisor.independent_projection Y
      have ht := ih m (by omega) (hv.projection e) (hd.projection e)
      rw [Variation.source_defect_sdim,he,(hp Y le_rfl).1,←hr,←Variation.source_defect_sdim] at ht
      exact ht
    by_contra he
    have hy' := lt_of_le_of_ne (nonneg Y) (Ne.symm he)
    let I := {S : Set (Fin k) // S ≠ univ}
    have hs (S : I) : project (places S.val) Y = whole (power (Nat.card S.val)).X := by
      have hm : Nat.card S.val < k := by
        simpa only [Nat.card_coe_set_eq,Nat.card_fin] using ncard_lt_card S.property
      have ht := ih _ hm (hv.projection (places S.val)) (hd.projection (places S.val))
      by_contra hn
      exact (positive_of_proper (project_full _ (places_injective S.val) hy) hn).ne' ht
    choose D hD hn hb using fun i : I => dominant a hy hy' i.val (hs i)
    have hD' := bounds_union (Y := Y) (fun i => ⟨hD i,hn i⟩)
    let E := {x | point x ∈ optima (system a k).data.e (inside (Y : Set (power k).X)) ∧ x ∈ points a k}
    have hE : E.Finite := finite_system_points (a := a) Y.isClosed
    have hE' : ¬ (Y : Set (power k).X) ⊆ E := by
      intro hu
      letI : Finite E := hE.to_subtype
      obtain ⟨x,hx⟩ := Cover.one_member Y.isIrreducible (fun x : E => {x.val})
        (fun _ => isClosed_singleton) (fun y hy => ⟨⟨y,hu hy⟩,rfl⟩)
      have ht : 0 < k := by
        rw [Variation.source_defect_sdim,hy] at hy'
        have : 0 ≤ sdim Y := Int.natCast_nonneg _
        omega
      let i : Fin k := ⟨0,ht⟩
      exact hv i (parameters x.val i) fun y hy => congrArg (fun z => parameters z i) (hx hy)
    obtain ⟨hc,hp⟩ := bounds_join hD' ⟨hE.isClosed,hE'⟩
    apply hp
    rw [←hd]
    apply closure_minimal _ hc
    rintro x ⟨hx,hx'⟩
    by_cases hm : x ∈ ⋃ i, D i
    · exact .inl hm
    refine .inr ⟨⟨singleton_subset_iff.mpr hx,fun Z hZ hlt => ?_⟩,hx'⟩
    rw [Variation.source_defect_point,point_of_allowed a hx']
    refine lt_of_le_of_ne (floor_le a Z) fun he => ?_
    have hpos := sdim_strictMono (power k).smooth.1 hlt
    rw [(power k).point_dim] at hpos
    let i : I := ⟨frozen Z,frozen_ne_univ hpos⟩
    exact hm (mem_iUnion_of_mem i (hb i Z hZ rfl ((special_iff_floor a Z).mpr he.symm) (hlt.le rfl)))

theorem modular_mordell_lang (a : (power l).X) (Y : Subvariety (power k).X) : DensePoints a Y ↔ Special a Y := by
  refine ⟨fun hd => ⟨dense_varying (a := a) (project_moves Subset.rfl) (hd.projection _),?_⟩,Special.dense⟩
  have he : ((Y : Set (power k).X) ∩ points a k).Nonempty :=
    closure_nonempty_iff.mp (hd.symm ▸ Y.isIrreducible.nonempty)
  obtain ⟨x,hx,hp⟩ := he
  rintro y hy i ⟨c,hc⟩
  rw [(hc hy).trans (hc hx).symm]
  exact hp i

end
end ZilberPink.Legendre.HeckeExcess.Orbit

/-!
## Maximal members and optimal subvarieties with prescribed constant orbits

The irreducible components of the closure of the orbit points are
precisely the maximal members. If the input has relative defect at
most one, every proper optimum has the minimum defect.
-/

namespace ZilberPink.Legendre.HeckeExcess.Orbit

open Set Coordinates DisjointCusp TriangleCusp ModelObj Factors AffineLine
noncomputable section
variable {k l : ℕ} {a : (power l).X} {A : Set (power k).X} {Y : Subvariety (power k).X}

theorem maximal_of_density {P : Subvariety (power k).X → Prop} {T : Set (power k).X}
    (h : ∀ Z : Subvariety (power k).X, closure ((Z : Set (power k).X) ∩ T) = (Z : Set (power k).X) ↔ P Z)
    (hA : IsClosed A) : maximalMembers {Z ∈ inside A | P Z} = maximalMembers (inside (closure (A ∩ T))) := by
  letI := (power k).M.noetherian
  let E := A ∩ T
  have hk {Z : Subvariety (power k).X} (hz : Z ∈ maximalMembers (inside (closure E))) :
      Z ∈ inside A ∧ P Z := by
    refine ⟨hz.1.trans (closure_minimal inter_subset_left hA),(h Z).mp ?_⟩
    exact subset_antisymm (closure_minimal inter_subset_left Z.isClosed)
      ((GenericSlice.dense_in_component hz).trans (closure_mono fun _ hx => ⟨hx.2,hx.1.2⟩))
  have hs {Z : Subvariety (power k).X} (hz : Z ∈ inside A ∧ P Z) : Z ∈ inside (closure E) :=
    ((h Z).mpr hz.2).ge.trans (closure_mono (inter_subset_inter_left _ hz.1))
  ext Z
  constructor
  · intro hz
    obtain ⟨W,hw,hle⟩ := exists_maximal_inside isClosed_closure (hs hz.1)
    rcases hle.eq_or_lt with rfl | hlt
    · exact hw
    exact (hz.2 W (hk hw) hlt).elim
  exact fun hz => ⟨hk hz,fun W hw => hz.2 W (hs hw)⟩

theorem maximal_eq_components (a : (power l).X) (hA : IsClosed A) :
    maximalMembers {Z ∈ inside A | Special a Z} = maximalMembers (inside (closure (A ∩ points a k))) :=
  maximal_of_density (modular_mordell_lang a) hA

theorem finite_maximal (a : (power l).X) (hA : IsClosed A) : FiniteUnion {Z ∈ inside A | Special a Z} := by
  letI := (power k).M.noetherian
  apply (finiteUnion_iff_maximal (power k).smooth.1).mpr
  rw [maximal_eq_components a hA]
  exact finite_maximalMembers_inside isClosed_closure

theorem finite_optima_floor (a : (power l).X) (hA : IsClosed A) :
    {Z ∈ optima (system a k).data.e (inside A) | (system a k).data.e Z = baseRank a}.Finite := by
  refine (finite_maximal a hA).finite_maximal.subset ?_
  rintro Z ⟨ho,he⟩
  exact ⟨⟨ho.1,(special_iff_floor a Z).mpr he⟩,fun W hw hz =>
    (ho.2 W hw.1 hz).ne (he.trans ((special_iff_floor a W).mp hw.2).symm)⟩

theorem finite_optimal_special (a : (power l).X) (hA : IsClosed A) :
    {Z ∈ optima (joint k).V.data.e (inside A) | Special a Z}.Finite :=
  (finite_optima_floor a hA).subset fun Z hz => ⟨optimal a hz.1,(special_iff_floor a Z).mp hz.2⟩

theorem finite_optima (a : (power l).X) (hd : (system a k).data.e Y ≤ baseRank a + 1) :
    (optima (system a k).data.e (inside (Y : Set (power k).X))).Finite := by
  refine ((finite_optima_floor a Y.isClosed).insert Y).subset fun Z hz => ?_
  by_cases he : Z = Y
  · exact .inl he
  have hl := (hz.2 Y Subset.rfl (lt_of_le_of_ne (show Z ≤ Y from hz.1) he)).trans_le hd
  have hf := floor_le a Z
  exact .inr ⟨hz,by omega⟩

theorem finite_optima_on_slice (a : (power l).X)
    (hs : ∀ x ∈ (Y : Set (power k).X), range (parameters a) ⊆ range (parameters x))
    (hd : (joint k).V.data.e Y ≤ baseRank a + 1) :
    (optima (joint k).V.data.e (inside (Y : Set (power k).X))).Finite :=
  (finite_optima a ((defect_on_slice a Y hs).le.trans hd)).subset fun _ hz => optimal a hz

/-- The defect bound concerns only the nonconstant coordinates.
The input may have any number of independent constant coordinates. -/
theorem finite_optima_moving_one
    (hd : movingDefect Y ≤ 1) :
    (optima (joint k).V.data.e (inside (Y : Set (power k).X))).Finite := by
  obtain ⟨n,b,hb⟩ := exists_constants Y
  have hd' : (system b k).data.e Y ≤ baseRank b + 1 := hb.le.trans (add_le_add_right hd _)
  exact (finite_optima b hd').subset fun _ hz => optimal b hz

end
end ZilberPink.Legendre.HeckeExcess.Orbit

/-!
## Intersections with unions of Hecke orbits

On a weakly special member, the coordinatewise Hecke orbit of any
one of its points meets the member densely. This allows different
orbits in different slots and does not require including CM points.
-/

namespace ZilberPink.Legendre.HeckeExcess.Orbit

open Set Coordinates DisjointCusp TriangleCusp ModelObj Factors AffineLine
noncomputable section
variable {k l : ℕ} {a : (power l).X} {Y : Subvariety (power k).X} {x : (power k).X}

def tupleOrbit (x : (power k).X) : Set (power k).X :=
  {y | ∀ i, PeriodMatch (parameters x i) (parameters y i)}

private theorem dense_tuple (x : (power k).X) : Dense (tupleOrbit x) := by
  induction k with
  | zero => exact fun _ => subset_closure fun i => Fin.elim0 i
  | succ k ih =>
    let M := (power k).M
    have h (y : (power k).X) (hy : y ∈ tupleOrbit x.fst) (z : line.X) :
        ProjectiveModel.Product.mk y z ∈ closure (tupleOrbit x) := by
      refine map_mem_closure (M.regular_mk_left line.M y).continuous (dense_matches (coord_notMem x.snd) z) ?_
      exact fun _ ht i => Fin.cases ht (fun j => hy j) i
    rintro ⟨y,z⟩
    have ht := map_mem_closure (M.regular_mk_right line.M z).continuous (ih x.fst y) (fun w hw => h w hw z)
    exact closure_minimal Subset.rfl isClosed_closure ht

private theorem project_eq {n : ℕ} (r : Fin n → Fin k) (y : (power k).X) (i : Fin n) :
    parameters (projection r y) i = parameters y (r i) := congrFun (projection_values r y) i

private theorem dense_zero (hd : (joint k).V.data.e Y = 0) (hx : x ∈ (Y : Set (power k).X)) :
    (Y : Set (power k).X) ⊆ closure ((Y : Set (power k).X) ∩ tupleOrbit x) := by
  obtain ⟨z,hz,h,he⟩ := (ordinary_decomposition k).domain_pattern (origin.slot_regular line k) Y
  let n := (parameterClasses (parameters z)).ncard
  obtain ⟨v,hv⟩ : ∃ v : Fin n → Fin k, ∀ i, parameters z i ∉ exceptional →
      ∃ j, PeriodMatch (parameters z (v j)) (parameters z i) := exists_representatives (parameters z)
  let F := projection_regular v
  have ht : sdim Y = n := by
    rw [Variation.source_defect_sdim,he] at hd
    exact (sub_eq_zero.mp hd).symm
  have hA : F.imageClosure Y = whole (power n).X := by
    have hi : Function.Injective (fun y : (power k).X => (Classical.arbitrary origin.X,parameters y)) :=
      fun _ _ hh => parameters_injective (congrArg Prod.snd hh)
    have hs := (power k).image_dimension_of_finite_fiber (power n) F hz (h.finite_fiber hi hv (projection v z))
    by_contra hn
    have hh := sdim_strictMono (power n).smooth.1 (lt_of_le_of_ne (le_whole _) hn)
    rw [dimension_whole,hs,ht] at hh
    exact hh.false
  let H := tupleOrbit (projection v x)
  refine F.subset_closed_of_dense_image Y (H := H) (by rw [hA]; exact subset_univ _)
    (fun y _ => dense_tuple _ y) isClosed_closure ?_
  rintro y ⟨hy,hm⟩
  refine subset_closure ⟨hy,fun i => ?_⟩
  by_cases hi : parameters z i ∈ exceptional
  · have he : parameters x i = parameters y i := (h.fixed _ hi _ hx).trans (h.fixed _ hi _ hy).symm
    rw [he]
    exact Related.refl _
  obtain ⟨j,hj⟩ := hv i hi
  have hh := hm j
  rw [project_eq,project_eq] at hh
  exact Related.trans (Related.symm (h.related hx hj)) (Related.trans hh (h.related hy hj))

theorem dense_matches_of_moving (hd : movingDefect Y = 0)
    (hx : x ∈ (Y : Set (power k).X)) : closure ((Y : Set (power k).X) ∩ tupleOrbit x) = (Y : Set (power k).X) := by
  let e := places (frozen Y)ᶜ
  have ht := dense_zero hd (show projection e x ∈ (moving Y : Set _) from subset_closure ⟨x,hx,rfl⟩)
  refine subset_antisymm (closure_minimal inter_subset_left Y.isClosed)
    ((projection_regular e).subset_closed_of_dense_image Y inter_subset_left ht isClosed_closure ?_)
  rintro y ⟨hy,_,hm⟩
  refine subset_closure ⟨hy,fun i => ?_⟩
  by_cases hi : i ∈ frozen Y
  · obtain ⟨c,hc⟩ := hi
    rw [(hc hx).trans (hc hy).symm]
    exact Related.refl _
  obtain ⟨j,rfl⟩ := exists_place (S := (frozen Y)ᶜ) hi
  have hh := hm j
  rw [project_eq,project_eq] at hh
  exact hh

theorem dense_iff_meets (a : (power l).X) {T : Set (power k).X} (ht : T ⊆ points a k)
    (hm : ∀ x ∈ T, tupleOrbit x ⊆ T) (Y : Subvariety (power k).X) :
    closure ((Y : Set (power k).X) ∩ T) = (Y : Set (power k).X) ↔
      movingDefect Y = 0 ∧ ((Y : Set (power k).X) ∩ T).Nonempty := by
  constructor
  · intro he
    have hd : DensePoints a Y := subset_antisymm (closure_minimal inter_subset_left Y.isClosed)
      (he.ge.trans (closure_mono (inter_subset_inter_right _ ht)))
    exact ⟨((modular_mordell_lang a Y).mp hd).1,closure_nonempty_iff.mp (he.symm ▸ Y.isIrreducible.nonempty)⟩
  rintro ⟨hd,x,hx,hx'⟩
  exact subset_antisymm (closure_minimal inter_subset_left Y.isClosed)
    ((dense_matches_of_moving hd hx).ge.trans (closure_mono (inter_subset_inter_right _ (hm _ hx'))))

theorem maximal_meeting_eq_components (a : (power l).X) {A T : Set (power k).X}
    (ht : T ⊆ points a k) (hm : ∀ x ∈ T, tupleOrbit x ⊆ T) (hA : IsClosed A) :
    maximalMembers {Z ∈ inside A | movingDefect Z = 0 ∧
      ((Z : Set (power k).X) ∩ T).Nonempty} = maximalMembers (inside (closure (A ∩ T))) :=
  maximal_of_density (dense_iff_meets a ht hm) hA

end
end ZilberPink.Legendre.HeckeExcess.Orbit
