import ZilberPink.Geometric.Factors
import ZilberPink.ModularOrbits.ConstantFactors
import ZilberPink.EllipticFactorFull
import ZilberPink.Geometric.Families

/-!
# Freezing coordinates in a Legendre power

On a relative open set, a weak optimum with a fixed set of frozen
slots retains the generic orbit rank on the complementary slots.
-/

/-!
## Moving rank in an ordinary power of the Legendre line

If one member has exactly the slots in a set frozen, no generic
isogeny class in the input meets both parts of the partition.
-/

namespace ZilberPink.Legendre.HeckeExcess.Orbit

open Set Coordinates DisjointCusp TriangleCusp ModelObj Factors AffineLine WeightedVariation
open private orbit orbit_eq orbits finite_orbits generic_projection frozen_match
  from ZilberPink.ModularOrbits.ConstantFactors
noncomputable section
variable {k m : ℕ} {W Y : Subvariety (power k).X}

private def slotSystem (i : Fin k) : WeightedVariation (power k).M 1 :=
  pullback (origin.slot_regular line k i) standard

private def selected (e : Fin m → Fin k) : WeightedVariation (power k).M 1 :=
  pullback (projection_regular e) (joint m)

private theorem selected_sum (e : Fin m → Fin k) :
    selected e = sum (List.ofFn (fun i => slotSystem (e i))) :=
  (power k).pullback_joint_powerMap origin line standard
    ((power k).M.regular_const origin.M (Classical.arbitrary origin.X))
    (fun i => origin.slot_regular line k (e i))

private theorem selected_represents (e : Fin m → Fin k) (i : Fin m) :
    (selected e).V.LocalHodgeRepresentation (slotSystem (e i)).V := by
  rw [selected_sum]
  exact (quotient_of_mem (List.mem_ofFn.mpr ⟨i,rfl⟩)).representation

private theorem represents_selected (e : Fin m → Fin k) :
    (joint k).V.LocalHodgeRepresentation (selected e).V := by
  rw [selected_sum]
  apply representation_sum
  rintro _ hu
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
  apply (quotient_of_mem ?_).representation
  exact List.mem_map.mpr ⟨e i,List.mem_finRange _,rfl⟩

private theorem represents_joint (S : Set (Fin k)) :
    ((selected (places S)).plus (selected (places Sᶜ))).V.LocalHodgeRepresentation (joint k).V := by
  apply representation_sum
  rintro _ hu
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
  by_cases hi : i ∈ S
  · obtain ⟨j,rfl⟩ := exists_place hi
    exact (MovingField.left _ _).trans (selected_represents (places S) j)
  obtain ⟨j,rfl⟩ := exists_place (S := Sᶜ) hi
  exact (MovingField.right _ _).trans (selected_represents (places Sᶜ) j)

theorem project_rank_eq_of_rank_eq (e : Fin m → Fin k) (hw : W ≤ Y)
    (he : (joint k).V.data.a W = (joint k).V.data.a Y) :
    (joint m).V.data.a (project e W) = (joint m).V.data.a (project e Y) := by
  have hb := (represents_selected e).increment (power k).smooth hw
  have hc := (selected e).V.domain_mono hw
  have hd : (selected e).V.data.a W = (selected e).V.data.a Y := by omega
  exact ((joint m).V.pullback_ranks (projection_regular e) (power m).smooth W).2.symm.trans
    (hd.trans ((joint m).V.pullback_ranks (projection_regular e) (power m).smooth Y).2)

theorem project_rank_eq_of_moving (S : Set (Fin k)) (e : Fin m → Fin k) (he : ∀ i, e i ∉ S)
    (hw : W ≤ Y) (hr : (joint (Nat.card ↥Sᶜ)).V.data.a (project (places Sᶜ) W) =
      (joint (Nat.card ↥Sᶜ)).V.data.a (project (places Sᶜ) Y)) :
    (joint m).V.data.a (project e W) = (joint m).V.data.a (project e Y) := by
  choose g hg using fun i => exists_place (S := Sᶜ) (he i)
  have hp : project (places Sᶜ) W ≤ project (places Sᶜ) Y := closure_mono (image_mono hw)
  have h := project_rank_eq_of_rank_eq g hp hr
  have ha (T : Subvariety (power k).X) : project g (project (places Sᶜ) T) = project e T := by
    rw [←show places Sᶜ ∘ g = e from funext hg]
    exact image_projection (origin.slot_regular line k) T _ _
  rwa [ha,ha] at h

theorem partition_rank (S : Set (Fin k)) (hw : W ≤ Y) (hf : frozen W = S) :
    (joint k).V.data.a Y = (joint (Nat.card S)).V.data.a (project (places S) Y) +
      (joint (Nat.card ↥Sᶜ)).V.data.a (project (places Sᶜ) Y) := by
  let a : (power 0).X := Classical.arbitrary _
  obtain ⟨x,hx,h⟩ := exists_pattern (slots_regular a k) Y
  have h' : Pattern (slots a k) W (Factors.values (slots a k) x) :=
    ⟨fun i hi y hy => h.fixed i hi y (hw hy),fun i j hij => by
      obtain ⟨G,hG,hh⟩ := h.curve i j hij
      exact ⟨G,hG,fun y hy => hh y (hw hy)⟩⟩
  let F := orbits (parameters x ∘ places S)
  let M := orbits (parameters x ∘ places Sᶜ)
  have he : orbits (parameters x) = F ∪ M := by
    apply subset_antisymm
    · rintro _ ⟨i,hi,rfl⟩
      by_cases hs : i ∈ S
      · obtain ⟨j,rfl⟩ := exists_place hs
        exact .inl ⟨j,hi,rfl⟩
      obtain ⟨j,rfl⟩ := exists_place (S := Sᶜ) hs
      exact .inr ⟨j,hi,rfl⟩
    rintro _ (⟨i,hi,rfl⟩|⟨j,hj,rfl⟩)
    · exact ⟨places S i,hi,rfl⟩
    exact ⟨places Sᶜ j,hj,rfl⟩
  have hd : Disjoint F M := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,_,hi⟩ ⟨j,_,rfl⟩
    obtain ⟨c,hc⟩ := hf.ge (places_mem S i)
    apply places_mem Sᶜ j
    apply hf.le
    apply frozen_match a h' (fun y hy => (value_left a y (places S i)).trans (hc hy))
    rw [value_left]
    exact orbit_eq.mp hi
  have hp : project id Y = Y := by
    apply SetLike.coe_injective
    change closure (projection id '' (Y : Set (power k).X)) = _
    have hz : projection (id : Fin k → Fin k) = id :=
      funext fun y => parameters_injective (projection_values id y)
    rw [hz,image_id,Y.isClosed.closure_eq]
  have hr := generic_projection a id hx h
  rw [hp,Function.comp_id,he,ncard_union_eq hd (finite_orbits _) (finite_orbits _),Nat.cast_add] at hr
  rw [generic_projection a (places S) hx h,generic_projection a (places Sᶜ) hx h]
  exact hr

theorem period_dimension (Y : Subvariety (power k).X) : (joint k).V.data.p Y = sdim Y := by
  have h := standard_power_period_bound origin k Y
  rw [origin_dimension,zero_add] at h
  exact le_antisymm ((joint k).V.period_le_sdim Y) h

theorem project_period_zero (e : Fin m → Fin k) :
    (joint m).V.data.p (project e Y) = 0 ↔ ∀ i, e i ∈ frozen Y := by
  obtain ⟨x,hx⟩ := Y.isIrreducible.nonempty
  let z := projection e x
  let Z := project e Y
  have hz : point z ≤ Z := singleton_subset_iff.mpr (subset_closure ⟨x,hx,rfl⟩)
  rw [period_dimension]
  constructor
  · intro h i
    have he : point z = Z := hz.eq_or_lt.resolve_right fun hn => by
      have hl := sdim_strictMono (power m).smooth.1 hn
      rw [(power m).point_dim,h] at hl
      exact hl.false
    refine ⟨parameters z i,fun y hy => ?_⟩
    have ht : projection e y = z := he.ge (subset_closure ⟨y,hy,rfl⟩)
    exact (congrFun (projection_values e y) i).symm.trans (congrArg (fun t => parameters t i) ht)
  intro h
  have hu : Z ≤ point z := by
    apply closure_minimal _ isClosed_singleton
    rintro _ ⟨y,hy,rfl⟩
    apply parameters_injective
    funext i
    obtain ⟨c,hc⟩ := h i
    exact (congrFun (projection_values e y) i).trans
      ((hc hy).trans ((hc hx).symm.trans (congrFun (projection_values e x) i).symm))
  exact (congrArg sdim (hu.antisymm hz)).trans ((power m).point_dim z)

theorem active_slot (i : Fin k) : 0 < (joint 1).V.data.p (project (fun _ => i) Y) ↔ i ∉ frozen Y := by
  let e : Fin 1 → Fin k := fun _ => i
  have hp : 0 ≤ (joint 1).V.data.p (project e Y) := by
    rw [period_dimension]
    exact Int.natCast_nonneg _
  exact ⟨fun h hi => h.ne' ((project_period_zero e).mpr (fun _ => hi)),
    fun hi => lt_of_le_of_ne hp fun he => hi ((project_period_zero e).mp he.symm 0)⟩

private theorem selected_rank (e : Fin m → Fin k) (Y : Subvariety (power k).X) :
    (selected e).V.data.a Y = (joint m).V.data.a (project e Y) :=
  ((joint m).V.pullback_ranks (projection_regular e) (power m).smooth Y).2

private theorem selected_period (e : Fin m → Fin k) (Y : Subvariety (power k).X) :
    (selected e).V.data.p Y = (joint m).V.data.p (project e Y) :=
  (joint m).V.pullback_period (projection_regular e) (power m).smooth Y

private theorem active_rank (e : Fin m → Fin k) (h : ∀ i, e i ∉ frozen Y) :
    (selected e).V.restrictedMonodromyRank (A := power k) Y = (selected e).V.data.a Y := by
  rw [selected_sum]
  apply Variation.sum_orbit_of_full
  rintro _ hu
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
  let g : Fin 1 → Fin k := fun _ => e i
  have he : selected g = slotSystem (e i) := by
    rw [selected_sum]
    exact sum_singleton _
  rw [←he]
  have hp : 0 < (selected g).V.data.p Y := by
    rw [selected_period]
    exact (active_slot _).mpr (h i)
  have ha : (selected g).V.data.a Y ≤ 1 := by
    rw [selected_rank]
    exact ((joint 1).V.domain_mono (le_whole _)).trans_eq (standard_power_domain origin 1)
  have hb := (selected g).V.restrictedMonodromyRank_bounds (A := power k) Y
  omega

theorem restricted_rank_le_project (S : Set (Fin k))
    (hp : (joint (Nat.card S)).V.data.p (project (places S) Y) = 0) :
    (joint k).V.restrictedMonodromyRank (A := power k) Y ≤
      (joint (Nat.card ↥Sᶜ)).V.data.a (project (places Sᶜ) Y) := by
  let U := selected (places S)
  let T := selected (places Sᶜ)
  have hu := U.V.restricted_rank_zero (B := power k) ((selected_period _ Y).trans hp)
  have h := (Variation.plus_monodromy_bounds (B := power k) U T Y).1
  rw [hu,zero_add] at h
  exact ((represents_joint S).restricted_monodromy_le (B := power k) Y).trans
    (h.trans ((T.V.restrictedMonodromyRank_bounds (A := power k) Y).2.trans_eq (selected_rank _ Y)))

theorem stationary_rank_le_project (S : Set (Fin k)) (hs : frozen Y ⊆ S) :
    (joint k).V.data.a Y - (joint k).V.restrictedMonodromyRank (A := power k) Y ≤
      (joint (Nat.card S)).V.data.a (project (places S) Y) -
        (joint (Nat.card S)).V.data.p (project (places S) Y) := by
  let U := selected (places S)
  let T := selected (places Sᶜ)
  have ht : T.V.restrictedMonodromyRank (A := power k) Y = T.V.data.a Y :=
    active_rank _ (fun i hi => places_mem Sᶜ i (hs hi))
  have hj : (joint k).V.LocalHodgeRepresentation (U.plus T).V :=
    representation_pair (represents_selected _) (represents_selected _)
  have hr := hj.restricted_monodromy_le (B := power k) Y
  have ha : (joint k).V.data.a Y ≤ (U.plus T).V.data.a Y := (represents_joint S).orbit_le Y
  have h := (Variation.plus_monodromy_bounds (B := power k) U T Y).2
  rw [ht,sub_self,add_zero] at h
  exact (sub_le_sub ha hr).trans (h.trans (sub_le_sub (selected_rank _ Y).le
    ((selected_period _ Y).ge.trans (U.V.restrictedMonodromyRank_bounds (A := power k) Y).1)))

theorem restricted_rank (Y : Subvariety (power k).X) :
    (joint k).V.restrictedMonodromyRank (A := power k) Y =
      (joint (Nat.card ↥(frozen Y)ᶜ)).V.data.a (moving Y) := by
  let S := frozen Y
  have hz := (project_period_zero (Y := Y) (places S)).mpr (places_mem S)
  refine le_antisymm (restricted_rank_le_project S hz) ?_
  have h := stationary_rank_le_project (Y := Y) S Subset.rfl
  rw [partition_rank S le_rfl rfl,hz,sub_zero] at h
  exact sub_le_iff_le_add.mp h |> le_of_add_le_add_left

end
end ZilberPink.Legendre.HeckeExcess.Orbit

/-!
## Moving projection of weakly optimal members

For each partition of the slots, weakly optimal members meeting
a common nonempty relative open have full generic rank on the
moving slots and the expected dimension in the remaining fiber.
-/

namespace ZilberPink.Legendre.HeckeExcess.Orbit

open Set Coordinates DisjointCusp TriangleCusp HorizontalDimension
noncomputable section

variable {k m : ℕ} {B : ModelObj} {f : B.X → (power k).X}
  (hf : B.M.RegularInCharts (power k).M f)

private def projected (e : Fin m → Fin k) :=
  ((joint m).V.pullback (projection_regular e)).pullback hf

private theorem projected_period (e : Fin m → Fin k) (Y : Subvariety B.X) :
    (projected hf e).data.p Y = (joint m).V.data.p (project e (hf.imageClosure Y)) :=
  (((joint m).V.pullback (projection_regular e)).pullback_period hf (power k).smooth Y).trans
    ((joint m).V.pullback_period (projection_regular e) (power m).smooth _)

private theorem projected_flat (S : Set (Fin k)) (Y : Subvariety B.X) :
    (projected hf (places S)).data.p Y = 0 ↔ S ⊆ frozen (hf.imageClosure Y) := by
  rw [projected_period,project_period_zero]
  refine ⟨fun h i hi => ?_,fun h j => h (places_mem S j)⟩
  obtain ⟨j,rfl⟩ := exists_place hi
  exact h j

private theorem projected_active (S : Set (Fin k)) (Y : Subvariety B.X) :
    (∀ i : ↥Sᶜ, 0 < (projected hf (fun _ : Fin 1 => i.val)).data.p Y) ↔
      frozen (hf.imageClosure Y) ⊆ S := by
  simp only [projected_period,active_slot]
  exact ⟨fun h i hi => by_contra fun hn => h ⟨i,hn⟩ hi,fun h i hi => i.property (h hi)⟩

theorem moving_fiber_stratum (Y : Subvariety B.X) (S : Set (Fin k)) :
    ∃ O, IsOpen O ∧ ((Y : Set B.X) ∩ O).Nonempty ∧
      ∀ W ∈ optima (weakDefect (B := B) ((joint k).V.pullback hf)) (inside (Y : Set B.X)),
        ((W : Set B.X) ∩ O).Nonempty → frozen (hf.imageClosure W) = S →
          (joint (Nat.card ↥Sᶜ)).V.data.a (project (places Sᶜ) (hf.imageClosure W)) =
            (joint (Nat.card ↥Sᶜ)).V.data.a (project (places Sᶜ) (hf.imageClosure Y)) ∧
          sdim W = sdim Y - sdim (project (places S) (hf.imageClosure Y)) ∧
          ∀ T ≤ Y, W < T → ¬ S ⊆ frozen (hf.imageClosure T) := by
  by_cases hs : ∃ W ≤ Y, frozen (hf.imageClosure W) = S
  swap
  · exact ⟨univ,isOpen_univ,by simpa using Y.isIrreducible.nonempty,
      fun W hw _ hs' => (hs ⟨W,hw.1,hs'⟩).elim⟩
  obtain ⟨W₀,hw₀,hf₀⟩ := hs
  have ha := partition_rank S (show hf.imageClosure W₀ ≤ hf.imageClosure Y from
    closure_mono (image_mono hw₀)) hf₀
  let V := (joint k).V.pullback hf
  let U := projected hf (places S)
  let L := fun i : ↥Sᶜ => projected hf (fun _ : Fin 1 => i.val)
  let b := (joint (Nat.card ↥Sᶜ)).V.data.a (project (places Sᶜ) (hf.imageClosure Y))
  have h₀ (W : Subvariety B.X) (hw : W ≤ Y) (hp : U.data.p W = 0) :
      V.restrictedMonodromyRank (A := B) W ≤ b := by
    rw [(joint k).V.pullback_restrictedMonodromyRank hf W]
    have hu := (projected_period hf (places S) W).symm.trans hp
    refine (restricted_rank_le_project S hu).trans ((joint _).V.domain_mono ?_)
    exact closure_mono (image_mono (closure_mono (image_mono hw)))
  have h₁ (Z : Subvariety B.X) (hz : Z ≤ Y) (hr : V.data.a Z = V.data.a Y)
      (hp : ∀ i, 0 < (L i).data.p Z) : b + U.data.p Z ≤ V.restrictedMonodromyRank (A := B) Z := by
    have hZY : hf.imageClosure Z ≤ hf.imageClosure Y := closure_mono (image_mono hz)
    rw [((joint k).V.pullback_ranks hf (power k).smooth Z).2,
      ((joint k).V.pullback_ranks hf (power k).smooth Y).2] at hr
    have hi := stationary_rank_le_project S ((projected_active hf S Z).mp hp)
    rw [project_rank_eq_of_rank_eq (places S) hZY hr,hr,ha,←projected_period hf (places S) Z,
      ← (joint k).V.pullback_restrictedMonodromyRank hf Z] at hi
    dsimp only [b,U,V]
    omega
  obtain ⟨O,ho,hne,h⟩ := fiber_stratum V L U Y b h₀ h₁
  refine ⟨O,ho,hne,fun W hw hm he => ?_⟩
  obtain ⟨hr,hd,ht⟩ := h W hw hm ((projected_flat hf S W).mpr he.ge)
    ((projected_active hf S W).mpr he.le)
  rw [(joint k).V.pullback_restrictedMonodromyRank hf W, restricted_rank, moving, he] at hr
  rw [projected_period,period_dimension] at hd
  exact ⟨hr,hd,fun T hT hlt hs => (ht T hT hlt).ne' ((projected_flat hf S T).mpr hs)⟩

theorem moving_rank_stratum (Y : Subvariety B.X) (S : Set (Fin k)) :
    ∃ O, IsOpen O ∧ ((Y : Set B.X) ∩ O).Nonempty ∧
      ∀ W ∈ optima (weakDefect (B := B) ((joint k).V.pullback hf)) (inside (Y : Set B.X)),
        ((W : Set B.X) ∩ O).Nonempty → frozen (hf.imageClosure W) = S →
          (joint (Nat.card ↥Sᶜ)).V.data.a (project (places Sᶜ) (hf.imageClosure W)) =
            (joint (Nat.card ↥Sᶜ)).V.data.a (project (places Sᶜ) (hf.imageClosure Y)) := by
  obtain ⟨O,ho,hne,h⟩ := moving_fiber_stratum hf Y S
  exact ⟨O,ho,hne,fun W hw hm he => (h W hw hm he).1⟩

end
end ZilberPink.Legendre.HeckeExcess.Orbit
