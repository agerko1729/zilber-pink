import ZilberPink.CMGenericDensity
import ZilberPink.Geometric.Families
import ZilberPink.OrbitLoss.Surfaces
import ZilberPink.SliceDominanceDense

/-!
# Period defect near its minimum

When the moving period fills its orbit, points of orbit dimension
at most the stationary contribution are dense. The density test
below records a converse on an input at its own stationary rank.
-/

namespace ZilberPink.Coordinates.Variation
open Set
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) {Y : Subvariety B.X}

/-- This holds independently of any rigidity or arithmetic test. -/
theorem dense_of_full_moving (h : V.restrictedMonodromyRank Y ≤ V.data.p Y) :
    (Y : Set B.X) ⊆ closure {x | x ∈ (Y : Set B.X) ∧ V.pointOrbitRank x ≤ V.data.δ Y} := by
  let P := AnchorSpread.piece B Y
  let W := V.pullback P.regular
  let E := whole P.B.X
  let z := Classical.arbitrary P.B.X
  obtain ⟨D⟩ := W.exists_monodromySplit_smooth P.B.smooth z
  let U := D.moving.variation
  let C := D.fixed.variation
  have hp : W.data.p E = V.data.p Y := (V.pullback_period P.regular B.smooth E).trans
    (congrArg V.data.p P.image_of_whole)
  have ha : W.data.a E = V.data.a Y := (V.pullback_ranks P.regular B.smooth E).2.trans
    (congrArg V.data.a P.image_of_whole)
  have hm : U.data.a E ≤ U.data.p E := by
    rw [←D.orbitRank_at z,D.moving_period,hp]
    exact h
  have hc : C.data.a E ≤ V.data.δ Y := by
    have hh := (W.endSubsystem_representation P.B.smooth z D.fixed).period_add_orbit_le P.B.smooth D.zero E
    change W.data.p E + C.data.a E ≤ W.data.a E at hh
    rw [ha,hp] at hh
    exact le_sub_iff_add_le'.mpr hh
  have hr (x : P.B.X) (hx : U.pointOrbitRank x = 0) : V.pointOrbitRank (P.val x) ≤ V.data.δ Y := by
    have hh := U.directSum_domain_le C rfl (point x)
    change D.joint.V.data.a (point x) ≤ _ at hh
    rw [D.orbit,W.domain_point,U.domain_point,hx,zero_add] at hh
    exact hh.trans ((C.domain_mono (le_whole _)).trans hc)
  let T := closure {x | x ∈ (Y : Set B.X) ∧ V.pointOrbitRank x ≤ V.data.δ Y}
  have ht : range P.val ⊆ T := by
    rintro _ ⟨x,rfl⟩
    have hx : P.B.M.point x ∈ P.B.M.value ⁻¹' (E : Set P.B.X) := mem_univ _
    rw [←U.closure_rank_zero hm] at hx
    refine closure_minimal ?_ ((isClosed_closure.preimage P.regular.continuous).preimage P.B.M.continuous_value) hx
    rintro v ⟨_,hv⟩
    exact subset_closure ⟨(P.range_val.subset (mem_range_self _)).2,hr _ hv⟩
  exact P.closure_range.ge.trans (closure_minimal ht isClosed_closure)

/-- Density of points of rank at most the floor forces defect at most the floor. -/
def FloorRigidity (c : ℤ) : Prop :=
  ∀ Y : Subvariety B.X, (Y : Set B.X) ⊆ closure {x | x ∈ (Y : Set B.X) ∧ V.pointOrbitRank x ≤ c} →
    V.data.a Y ≤ c + V.data.p Y

end
end ZilberPink.Coordinates.Variation

/-!
## Period optima on inputs with at most one missing moving dimension

Use the stationary contribution of each input separately. It can
only increase on restriction. Thus a strict drop of the truncated
defect forces equality of the two stationary contributions and
full moving period dimension on the smaller input.
-/

namespace ZilberPink.Coordinates.Variation
open Set
noncomputable section
variable {A B : ModelObj} {r : ℕ} (V : Variation B.M r)

def MovingRigidAt (Y : Subvariety B.X) : Prop :=
  (Y : Set B.X) ⊆ closure {x | x ∈ (Y : Set B.X) ∧
    V.pointOrbitRank x ≤ V.data.a Y - V.restrictedMonodromyRank Y} →
    V.restrictedMonodromyRank Y ≤ V.data.p Y

def MovingRigidity : Prop := ∀ Y : Subvariety B.X, V.MovingRigidAt Y

/-- Dominance over the input suffices. The regular map can have
positive-dimensional fibers and can omit part of the input. -/
theorem movingRigidAt_pullback_iff {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)
    (Z : Subvariety A.X) :
    (V.pullback hf).MovingRigidAt Z ↔ V.MovingRigidAt (hf.imageClosure Z) := by
  unfold MovingRigidAt
  rw [V.pullback_restrictedMonodromyRank hf,(V.pullback_ranks hf B.smooth Z).2,
    V.pullback_period hf B.smooth Z]
  let Y := hf.imageClosure Z
  let H := {x | x ∈ (Y : Set B.X) ∧ V.pointOrbitRank x ≤ V.data.a Y - V.restrictedMonodromyRank Y}
  let K := {x | x ∈ (Z : Set A.X) ∧
    (V.pullback hf).pointOrbitRank x ≤ V.data.a Y - V.restrictedMonodromyRank Y}
  have he : K = (Z : Set A.X) ∩ f ⁻¹' H := by
    ext x
    exact ⟨fun hx => ⟨hx.1,subset_closure ⟨x,hx.1,rfl⟩,hx.2⟩,fun hx => ⟨hx.1,hx.2.2⟩⟩
  constructor
  · intro h hd
    apply h
    change (Z : Set A.X) ⊆ closure K
    rw [he,hf.closure_preimage_dense Z (fun _ hx => hx.1) hd]
  intro h hd
  apply h
  change closure (f '' (Z : Set A.X)) ⊆ closure H
  refine closure_minimal ?_ isClosed_closure
  apply image_subset_iff.mpr
  change (Z : Set A.X) ⊆ closure K at hd
  rw [he] at hd
  exact hd.trans (closure_minimal (fun _ hx => subset_closure hx.2) (isClosed_closure.preimage hf.continuous))

variable {V} {Y : Subvariety B.X}

theorem FloorRigidity.movingRigidAt
    (h : FloorRigidity (B:=B) V (V.data.a Y - V.restrictedMonodromyRank Y)) : V.MovingRigidAt Y := by
  intro hd
  have ht := h Y hd
  omega

theorem MovingRigidity.of_pieces
    (h : ∀ Y : Subvariety B.X, let P := AnchorSpread.piece B Y
      let W := V.pullback P.regular
      FloorRigidity (B:=P.B) W (W.data.a (whole P.B.X) - W.restrictedMonodromyRank (whole P.B.X))) :
    MovingRigidity (B:=B) V := by
  intro Y
  let P := AnchorSpread.piece B Y
  have hh := (V.movingRigidAt_pullback_iff P.regular (whole P.B.X)).mp (h Y).movingRigidAt
  rwa [P.image_of_whole] at hh

theorem MovingRigidity.pullback (h : MovingRigidity (B:=B) V)
    {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f) : MovingRigidity (B:=A) (V.pullback hf) :=
  fun Z => (V.movingRigidAt_pullback_iff hf Z).mpr (h _)

variable (h : MovingRigidity (B:=B) V)
include h

theorem MovingRigidity.dense_iff (Y : Subvariety B.X) :
    (Y : Set B.X) ⊆ closure {x | x ∈ (Y : Set B.X) ∧
      V.pointOrbitRank x ≤ V.data.a Y - V.restrictedMonodromyRank Y} ↔
      V.restrictedMonodromyRank Y = V.data.p Y := by
  constructor
  · exact fun hd => le_antisymm (h Y hd) (V.restrictedMonodromyRank_bounds Y).1
  intro he
  rw [he]
  exact V.dense_of_full_moving he.le

theorem MovingRigidity.drops :
    NonDenseDrops (fun Y => min (V.data.a Y - V.restrictedMonodromyRank Y + 1) (V.data.δ Y)) := by
  intro Y
  let c := fun Y : Subvariety B.X => V.data.a Y - V.restrictedMonodromyRank Y
  have hl (Z : Subvariety B.X) : c Z ≤ V.data.δ Z :=
    sub_le_sub_left (V.restrictedMonodromyRank_bounds Z).1 _
  have hm : Antitone c := V.stationary_rank_antitone
  by_cases hy : V.restrictedMonodromyRank Y = V.data.p Y
  · refine ⟨∅,isClosed_empty,empty_ssubset.mpr Y.isIrreducible.nonempty,fun Z hz hd => ?_⟩
    have he : c Y = V.data.δ Y := congrArg (V.data.a Y - ·) hy
    have := hl Z
    have := hm hz
    change min (c Z+1) (V.data.δ Z) < min (c Y+1) (V.data.δ Y) at hd
    omega
  let T := closure {x | x ∈ (Y : Set B.X) ∧ V.pointOrbitRank x ≤ c Y}
  have ht : T ⊂ (Y : Set B.X) := lt_of_le_of_ne (closure_minimal (fun _ hx => hx.1) Y.isClosed)
    (fun he => hy ((h.dense_iff Y).mp he.ge))
  refine ⟨T,isClosed_closure,ht,fun Z hz hd => ?_⟩
  change min (c Z+1) (V.data.δ Z) < min (c Y+1) (V.data.δ Y) at hd
  have h₀ := hl Z
  have h₁ := hm hz
  have he : V.data.δ Z = c Y := by omega
  have hu : V.restrictedMonodromyRank Z ≤ V.data.p Z := by
    have hh : V.data.δ Z = c Z := by omega
    unfold Data.δ c at hh
    omega
  exact (V.dense_of_full_moving hu).trans (closure_mono fun _ hx => ⟨hz hx.1,hx.2.trans_eq he⟩)

/-- The stationary dimension on the input is unrestricted. -/
theorem MovingRigidity.period_optima {Y : Subvariety B.X}
    (hd : V.restrictedMonodromyRank Y ≤ V.data.p Y + 1) :
    (optima V.data.δ (inside (Y : Set B.X))).Finite := by
  letI := B.M.noetherian
  refine (h.drops.finite_optima _ Y.isClosed).subset fun Z hz => ⟨hz.1,fun W hw hs => ?_⟩
  have ht := hz.2 Y Subset.rfl (hs.trans_le (show W ≤ Y from hw))
  have hu := hz.2 W hw hs
  have hm := V.stationary_rank_antitone (show W ≤ Y from hw)
  dsimp only [Data.δ] at ht hu hm ⊢
  omega

end
end ZilberPink.Coordinates.Variation
