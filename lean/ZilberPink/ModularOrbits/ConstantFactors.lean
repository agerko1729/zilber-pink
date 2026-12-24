import ZilberPink.HeckeSlicesFinite
import ZilberPink.IsogenyHeightQuadratic

/-!
# Generic orbit dimension after adjoining constants

At a point giving the generic pattern, no varying coordinate can
match a constant one. The fixed coordinates and the prescribed
constants contribute the number of distinct non-CM orbits in their
union.
-/

namespace ZilberPink.Legendre.HeckeExcess.Orbit

open Set Coordinates DisjointCusp TriangleCusp ModelObj Factors AffineLine
noncomputable section
variable {k l : ℕ} (a : (power l).X)

def allowed : Set ℂ := exceptional ∪ {t | ∃ j, PeriodMatch (parameters a j) t}

def points (k : ℕ) : Set (power k).X := {x | ∀ i, parameters x i ∈ allowed a}

private def orbit (t : ℂ) := {v | PeriodMatch t v}

private theorem orbit_eq {u v : ℂ} : orbit u = orbit v ↔ PeriodMatch u v := by
  constructor
  · intro h
    exact (show v ∈ orbit u from h.symm ▸ (show v ∈ orbit v from Related.refl _))
  intro h
  exact subset_antisymm (fun _ hx => Related.trans (Related.symm h) hx) (fun _ hx => Related.trans h hx)

private def orbits {n : ℕ} (u : Vec n) := (orbit ∘ u) '' {i | u i ∉ exceptional}

private theorem finite_orbits {n : ℕ} (u : Vec n) : (orbits u).Finite := (toFinite _).image _

private theorem card_orbits {n : ℕ} (u : Vec n) : (orbits u).ncard = (parameterClasses u).ncard := by
  let f := fun S : Set ℂ => u ⁻¹' S
  have hi : InjOn f (orbits u) := by
    rintro _ ⟨i,_,rfl⟩ _ ⟨j,_,rfl⟩ h
    exact orbit_eq.mpr ((same_class_iff (periods u) _ _).mp h)
  rw [←hi.ncard_image]
  congr 1
  exact (image_comp f (orbit ∘ u) _).symm

def slots (k : ℕ) : Fin (k+l) → (power k).X → Space twice :=
  Fin.append (origin.slot line k) (fun i _ => origin.slot line l i a)

theorem slots_regular (k : ℕ) (i : Fin (k+l)) : (power k).M.RegularInCharts line.M (slots a k i) := by
  induction i using Fin.addCases with
  | left i => rw [slots,Fin.append_left]; exact origin.slot_regular line k i
  | right i => rw [slots,Fin.append_right]; exact (power k).M.regular_const line.M _

def adjoin (k : ℕ) := select (S := power k) (slots a k) id

theorem regular (k : ℕ) : (power k).M.RegularInCharts (power (k+l)).M (adjoin a k) :=
  select_regular (slots_regular a k) id

def system (k : ℕ) := (joint (k+l)).V.pullback (regular a k)

theorem adjoin_values (x : (power k).X) : parameters (adjoin a k x) = Factors.values (slots a k) x :=
  select_values id x

theorem value_left (x : (power k).X) (i : Fin k) :
    Factors.values (slots a k) x (Fin.castAdd l i) = parameters x i := by
  rw [Factors.values,slots,Fin.append_left]
  rfl

theorem value_right (x : (power k).X) (i : Fin l) :
    Factors.values (slots a k) x (Fin.natAdd k i) = parameters a i := by
  rw [Factors.values,slots,Fin.append_right]
  rfl

def baseRank := (joint l).V.pointOrbitRank a

private theorem base_eq : baseRank a = (orbits (parameters a)).ncard := by
  rw [card_orbits]
  exact (ordinary_decomposition l).rank a

private theorem point_rank (x : (power k).X) :
    (system a k).pointOrbitRank x = (orbits (Factors.values (slots a k) x)).ncard := by
  rw [card_orbits,←adjoin_values]
  exact (ordinary_decomposition (k+l)).rank _

private theorem mem_orbits {y : ℂ} (hy : y ∉ twice) (hn : y ∉ exceptional) :
    orbit y ∈ orbits (parameters a) ↔ y ∈ allowed a := by
  constructor
  · rintro ⟨j,_,he⟩
    exact .inr ⟨j,orbit_eq.mp he⟩
  intro h
  obtain ⟨j,hj⟩ := h.resolve_left hn
  exact ⟨j,fun he => hn (IsogenyHeight.exceptional_of_match he hy hj),orbit_eq.mpr hj⟩

private theorem orbits_augmented (x : (power k).X) :
    orbits (Factors.values (slots a k) x) = orbits (parameters a) ∪ orbits (parameters x) := by
  apply subset_antisymm
  · rintro _ ⟨i,hi,rfl⟩
    induction i using Fin.addCases with
    | left j =>
      simp only [mem_setOf_eq,Function.comp_apply,value_left] at hi ⊢
      exact .inr ⟨j,hi,rfl⟩
    | right j =>
      simp only [mem_setOf_eq,Function.comp_apply,value_right] at hi ⊢
      exact .inl ⟨j,hi,rfl⟩
  rintro _ (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
  · exact ⟨Fin.natAdd k i,by simpa only [mem_setOf_eq,value_right],congrArg orbit (value_right _ _ _)⟩
  exact ⟨Fin.castAdd l i,by simpa only [mem_setOf_eq,value_left],congrArg orbit (value_left _ _ _)⟩

theorem point_of_allowed {x : (power k).X} (hx : x ∈ points a k) :
    (system a k).pointOrbitRank x = baseRank a := by
  have h : orbits (parameters x) ⊆ orbits (parameters a) := by
    rintro _ ⟨i,hi,rfl⟩
    exact (mem_orbits a (coord_notMem _) hi).mpr (hx i)
  rw [point_rank,orbits_augmented,union_eq_left.mpr h,base_eq]

abbrev moving (Y : Subvariety (power k).X) := project (places (frozen Y)ᶜ) Y

def Special (Y : Subvariety (power k).X) : Prop :=
  (joint (Nat.card ↥(frozen Y)ᶜ)).V.data.e (moving Y) = 0 ∧
    ∀ x ∈ (Y : Set (power k).X), ∀ i ∈ frozen Y, parameters x i ∈ allowed a

theorem exists_place {S : Set (Fin k)} {i : Fin k} (hi : i ∈ S) : ∃ j, places S j = i :=
  ⟨Finite.equivFin S ⟨i,hi⟩,congrArg Subtype.val ((Finite.equivFin S).symm_apply_apply ⟨i,hi⟩)⟩

theorem moving_dim (Y : Subvariety (power k).X) : sdim (moving Y) = sdim Y := by
  apply (projection_regular (places (frozen Y)ᶜ)).dimension_of_finite_fiberIn Y
  intro b
  apply Set.Subsingleton.finite
  rintro x ⟨hx,he⟩ y ⟨hy,he'⟩
  apply parameters_injective
  funext i
  by_cases h : i ∈ frozen Y
  · obtain ⟨c,hc⟩ := h
    exact (hc hx).trans (hc hy).symm
  obtain ⟨j,rfl⟩ := exists_place (S := (frozen Y)ᶜ) h
  exact (congrFun (projection_values _ x) j).symm.trans
    ((congrFun (congrArg parameters (he.trans he'.symm)) j).trans (congrFun (projection_values _ y) j))

private theorem frozen_match {Y : Subvariety (power k).X} {x : (power k).X}
    (h : Pattern (slots a k) Y (Factors.values (slots a k) x)) {i : Fin (k+l)} {j : Fin k} {c : ℂ}
    (hi : ∀ y ∈ (Y : Set (power k).X), Factors.values (slots a k) y i = c)
    (hm : PeriodMatch (Factors.values (slots a k) x i) (parameters x j)) : j ∈ frozen Y := by
  rw [←value_left a x j] at hm
  obtain ⟨G,hG,hg⟩ := h.curve _ _ hm
  let D := (fun z : PeriodSquare.Plane => z.snd) '' {z ∈ G.hull | coord z.fst = c}
  letI : Finite D := ((G.finite_slice hG 0 c).image _).to_subtype
  obtain ⟨u,hu⟩ := Cover.one_member Y.isIrreducible (fun u : D => (slots a k (Fin.castAdd l j)) ⁻¹' {u.val})
    (fun _ => isClosed_singleton.preimage (slots_regular a k _).continuous)
    (fun y hy => ⟨⟨_,⟨edge _ _ _ y,⟨hg y hy,hi y hy⟩,rfl⟩⟩,rfl⟩)
  exact ⟨coord u.val,fun y hy => (value_left a y j).symm.trans (congrArg coord (hu hy))⟩

private theorem generic_rank {Y : Subvariety (power k).X} {x : (power k).X} (hx : x ∈ (Y : Set (power k).X))
    (h : Pattern (slots a k) Y (Factors.values (slots a k) x)) :
    (system a k).data.a Y = (system a k).pointOrbitRank x := by
  apply le_antisymm _ ((system a k).domain_isGreatest Y |>.2 ⟨x,hx,rfl⟩)
  obtain ⟨y,hy,hr⟩ := ((system a k).domain_isGreatest Y).1
  rw [←hr,point_rank,point_rank,card_orbits,card_orbits]
  exact Int.ofNat_le.mpr (h.classes_le hy)

private theorem generic_projection {m : ℕ} (r : Fin m → Fin k)
    {Y : Subvariety (power k).X} {x : (power k).X} (hx : x ∈ (Y : Set (power k).X))
    (h : Pattern (slots a k) Y (Factors.values (slots a k) x)) :
    (joint m).V.data.a (project r Y) = (orbits (parameters x ∘ r)).ncard := by
  let V := (joint m).V.pullback (projection_regular r)
  let e := Fin.castAdd l ∘ r
  let f := slots a k ∘ e
  have hp : Pattern f Y (Factors.values f x) := ⟨fun i => h.fixed (e i),fun i j => h.curve (e i) (e j)⟩
  have he (y) : Factors.values f y = parameters y ∘ r := funext fun i => value_left a y (r i)
  have hr (y) : V.pointOrbitRank y = (parameterClasses (Factors.values f y)).ncard := by
    rw [he]
    exact ((ordinary_decomposition m).rank _).trans (congrArg (fun u => ((parameterClasses u).ncard:ℤ))
      (projection_values r y))
  rw [←((joint m).V.pullback_ranks (projection_regular r) (power m).smooth Y).2,card_orbits,←he x,←hr x]
  refine le_antisymm ?_ ((V.domain_isGreatest Y).2 ⟨x,hx,rfl⟩)
  obtain ⟨y,hy,hm⟩ := (V.domain_isGreatest Y).1
  rw [←hm,hr,hr]
  exact Int.ofNat_le.mpr (hp.classes_le hy)

private def constantClasses (Y : Subvariety (power k).X) (x : (power k).X) :=
  (orbit ∘ parameters x) '' {i | i ∈ frozen Y ∧ parameters x i ∉ exceptional}

private theorem generic_split {Y : Subvariety (power k).X} {x : (power k).X} (hx : x ∈ (Y : Set (power k).X))
    (h : Pattern (slots a k) Y (Factors.values (slots a k) x)) :
    (system a k).data.e Y = (orbits (parameters a) ∪ constantClasses Y x).ncard +
      (joint (Nat.card ↥(frozen Y)ᶜ)).V.data.e (moving Y) := by
  let S := frozen Y
  let r := places Sᶜ
  let C := orbits (parameters a) ∪ constantClasses Y x
  let M := orbits (parameters x ∘ r)
  have he : orbits (parameters x) = constantClasses Y x ∪ M := by
    apply subset_antisymm
    · rintro _ ⟨i,hi,rfl⟩
      by_cases hf : i ∈ S
      · exact .inl ⟨i,⟨hf,hi⟩,rfl⟩
      obtain ⟨j,rfl⟩ := exists_place (S := Sᶜ) hf
      exact .inr ⟨j,hi,rfl⟩
    rintro _ (⟨i,⟨_,hi⟩,rfl⟩|⟨j,hj,rfl⟩)
    · exact ⟨i,hi,rfl⟩
    exact ⟨r j,hj,rfl⟩
  have hd : Disjoint C M := by
    apply Set.disjoint_left.mpr
    rintro u hu ⟨j,_,rfl⟩
    apply places_mem Sᶜ j
    rcases hu with ⟨i,_,hi⟩ | ⟨i,⟨⟨c,hc⟩,_⟩,hi⟩
    · apply frozen_match a h (fun y _ => value_right a y i)
      rw [value_right]
      exact orbit_eq.mp hi
    apply frozen_match a h (fun y hy => (value_left a y i).trans (hc hy))
    rw [value_left]
    exact orbit_eq.mp hi
  have hc : C.Finite := (finite_orbits _).union ((toFinite _).image _)
  have hr : (system a k).data.a Y = C.ncard + (joint (Nat.card ↥Sᶜ)).V.data.a (project r Y) := by
    rw [generic_rank a hx h,point_rank,orbits_augmented,he,←union_assoc,
      ncard_union_eq hd hc (finite_orbits _),Nat.cast_add,generic_projection a r hx h]
  rw [Variation.source_defect_sdim,Variation.source_defect_sdim,moving_dim,hr,add_sub_assoc]

theorem floor_le (Y : Subvariety (power k).X) : baseRank a ≤ (system a k).data.e Y := by
  obtain ⟨x,hx,h⟩ := exists_pattern (slots_regular a k) Y
  rw [base_eq,generic_split a hx h]
  exact le_add_of_le_of_nonneg (Int.ofNat_le.mpr (ncard_le_ncard subset_union_left
    ((finite_orbits _).union ((toFinite _).image _)))) (nonneg (moving Y))

theorem special_iff_floor (Y : Subvariety (power k).X) : Special a Y ↔ (system a k).data.e Y = baseRank a := by
  obtain ⟨x,hx,h⟩ := exists_pattern (slots_regular a k) Y
  let C := orbits (parameters a) ∪ constantClasses Y x
  have hc : C.Finite := (finite_orbits _).union ((toFinite _).image _)
  have hd : (orbits (parameters a)).ncard ≤ C.ncard := ncard_le_ncard subset_union_left hc
  rw [generic_split a hx h,base_eq]
  change Special a Y ↔ (C.ncard:ℤ) + (joint (Nat.card ↥(frozen Y)ᶜ)).V.data.e (moving Y) = _
  constructor
  · rintro ⟨he,hf⟩
    have hm : C = orbits (parameters a) := union_eq_left.mpr (by
      rintro _ ⟨i,⟨hi,hn⟩,rfl⟩
      exact (mem_orbits a (coord_notMem _) hn).mpr (hf x hx i hi))
    rw [hm,he,add_zero]
  intro he
  have hn := nonneg (moving Y)
  have hh : orbits (parameters a) = C := eq_of_subset_of_ncard_le subset_union_left (by omega) hc
  refine ⟨by omega,fun y hy i hi => ?_⟩
  obtain ⟨c,hc⟩ := hi
  rw [show parameters y i = parameters x i from (hc hy).trans (hc hx).symm]
  by_cases hp : parameters x i ∈ exceptional
  · exact .inl hp
  exact (mem_orbits a (coord_notMem _) hp).mp (hh.ge (.inr ⟨i,⟨⟨c,hc⟩,hp⟩,rfl⟩))

theorem defect_on_slice (Y : Subvariety (power k).X)
    (h : ∀ x ∈ (Y : Set (power k).X), range (parameters a) ⊆ range (parameters x)) :
    (system a k).data.e Y = (joint k).V.data.e Y := by
  have he : (system a k).pointOrbitRank '' (Y : Set (power k).X) =
      (joint k).V.pointOrbitRank '' (Y : Set (power k).X) := by
    apply image_congr
    intro x hx
    have hf : orbits (parameters a) ⊆ orbits (parameters x) := by
      rintro _ ⟨i,hi,rfl⟩
      obtain ⟨j,hj⟩ := h x hx (mem_range_self i)
      exact ⟨j,show parameters x j ∉ exceptional from hj.symm ▸ hi,congrArg orbit hj⟩
    rw [point_rank,orbits_augmented,union_eq_right.mpr hf,card_orbits]
    exact ((ordinary_decomposition k).rank _).symm
  exact congrArg (· - sdim Y) ((he ▸ (system a k).domain_isGreatest Y).unique ((joint k).V.domain_isGreatest Y))

private theorem classes_mono {Y Z : Subvariety (power k).X} (hz : Z ≤ Y)
    {x y : (power k).X} (hx : x ∈ (Y : Set (power k).X)) (hy : y ∈ (Z : Set (power k).X)) :
    constantClasses Y x ⊆ constantClasses Z y := by
  rintro _ ⟨i,⟨⟨c,hc⟩,hi⟩,rfl⟩
  have he : parameters y i = parameters x i := (hc (hz hy)).trans (hc hx).symm
  exact ⟨i,⟨⟨c,fun _ ht => hc (hz ht)⟩,he.symm ▸ hi⟩,congrArg orbit he⟩

private theorem split {Y : Subvariety (power k).X} {x : (power k).X} (hx : x ∈ (Y : Set (power k).X)) :
    (system a k).data.e Y = (orbits (parameters a) ∪ constantClasses Y x).ncard +
      (joint (Nat.card ↥(frozen Y)ᶜ)).V.data.e (moving Y) := by
  obtain ⟨y,hy,h⟩ := exists_pattern (slots_regular a k) Y
  rw [generic_split a hy h,subset_antisymm (classes_mono le_rfl hy hx) (classes_mono le_rfl hx hy)]

private theorem difference {Y : Subvariety (power k).X} {x : (power k).X} (hx : x ∈ (Y : Set (power k).X)) :
    (system a k).data.e Y - (joint k).V.data.e Y = (orbits (parameters a) \ constantClasses Y x).ncard := by
  let b : (power 0).X := Classical.arbitrary _
  have he : (system b k).data.e Y = (joint k).V.data.e Y :=
    defect_on_slice b Y (fun _ _ _ ⟨i,_⟩ => Fin.elim0 i)
  have hb : orbits (parameters b) = ∅ := eq_empty_of_forall_notMem fun _ ⟨i,_⟩ => Fin.elim0 i
  rw [←he,split b hx,hb,empty_union,split a hx]
  let S := orbits (parameters a)
  let T := constantClasses Y x
  have hd : Disjoint (S \ T) T := Set.disjoint_left.mpr (fun _ h => h.2)
  have hn : (S ∪ T).ncard = (S \ T).ncard + T.ncard := by
    rw [show S ∪ T = (S \ T) ∪ T by ext; simp,
      ncard_union_eq hd ((finite_orbits _).subset (fun _ ht => ht.1)) ((toFinite _).image _)]
  rw [hn,Nat.cast_add]
  abel

theorem difference_mono : Monotone (fun Y => (system a k).data.e Y - (joint k).V.data.e Y) := by
  intro Z Y hz
  obtain ⟨x,hx⟩ := Z.isIrreducible.nonempty
  dsimp only
  rw [difference a hx,difference a (hz hx)]
  exact Int.ofNat_le.mpr (ncard_le_ncard
    (fun _ hu => ⟨hu.1,fun hv => hu.2 (classes_mono hz (hz hx) hx hv)⟩)
    ((finite_orbits _).subset (fun _ hu => hu.1)))

/-- Adjoining fixed slots preserves optimality. The added rank counts prescribed
orbits absent from the frozen slots, so it can only decrease under restriction. -/
theorem optimal {A : Set (power k).X} {Z : Subvariety (power k).X}
    (h : Z ∈ optima (joint k).V.data.e (inside A)) : Z ∈ optima (system a k).data.e (inside A) := by
  refine ⟨h.1,fun Y hy hz => ?_⟩
  have he := difference_mono a hz.le
  dsimp only at he
  have ht := h.2 Y hy hz
  omega

theorem defect_of_frozen (Y : Subvariety (power k).X)
    (h : ∀ x ∈ (Y : Set (power k).X), ∀ i ∈ frozen Y, parameters x i ∈ allowed a) :
    (system a k).data.e Y = baseRank a + (joint (Nat.card ↥(frozen Y)ᶜ)).V.data.e (moving Y) := by
  obtain ⟨x,hx⟩ := Y.isIrreducible.nonempty
  rw [split a hx,base_eq,union_eq_left.mpr (show constantClasses Y x ⊆ orbits (parameters a) from ?_)]
  rintro _ ⟨i,⟨hi,hn⟩,rfl⟩
  exact (mem_orbits a (coord_notMem _) hn).mpr (h x hx i hi)

def movingDefect (Y : Subvariety (power k).X) := (joint (Nat.card ↥(frozen Y)ᶜ)).V.data.e (moving Y)

theorem exists_constants (Y : Subvariety (power k).X) :
    ∃ (n : ℕ) (b : (power n).X), (system b k).data.e Y = baseRank b + movingDefect Y := by
  obtain ⟨x,hx⟩ := Y.isIrreducible.nonempty
  let e := places (frozen Y)
  let b := projection e x
  refine ⟨_,b,defect_of_frozen b Y ?_⟩
  intro y hy i hi
  obtain ⟨j,hj⟩ := exists_place hi
  obtain ⟨c,hc⟩ := hi
  have he : parameters b j = parameters x (e j) := congrFun (projection_values e x) j
  refine .inr ⟨j,?_⟩
  rw [he,show e j = i from hj,(hc hy).trans (hc hx).symm]
  exact Related.refl _

end
end ZilberPink.Legendre.HeckeExcess.Orbit
