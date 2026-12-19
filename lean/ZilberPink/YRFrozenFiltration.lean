import ZilberPink.YRFrozenEquivariant
import ZilberPink.ASNhood
import ZilberPink.FAProjector

/-!
# The induced filtration on the recovered Lie system

Pulling the marked filtration of the restricted endomorphism
system back by the Lie inclusion gives the moving filtration
along every path. The inclusion also gives a local Hodge
subobject on the original smooth base.
-/

namespace ZilberPink.Coordinates.WeightZeroMap

open FixedPart SplitAnalytic Matrix

variable {r s : ℕ} {A : Matrix (Fin s) (Fin r) ℂ}
    {a : Fin r → ℤ} {b : Fin s → ℤ} {B : Mat r} {C : Mat s}

theorem injective_step_iff (h : WeightZeroMap A a B b C) (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    (hi : Function.Injective A.mulVec) (p : ℤ) (v : Vec r) :
    A.mulVec v ∈ step b C p ↔ v ∈ step a B p := by
  have he : (projector b C p).mulVec (A.mulVec v) = A.mulVec ((projector a B p).mulVec v) := by
    rw [← sum_hodgeComponent a hB v]
    simp only [mulVec_sum]
    apply Finset.sum_congr rfl
    intro q _
    have hv := hodgeComponent_mem a B v q
    rw [project_piece hC (h.maps_piece hB hC _ hv), project_piece hB hv, mulVec_smul]
  rw [FlatFlag.mem_step_iff_projector C hC, he, hi.eq_iff, FlatFlag.mem_step_iff_projector B hB]

end ZilberPink.Coordinates.WeightZeroMap

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Set Arithmetic EndHodge

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z) (B : D.moving.variation.SquareSpan z hs)

theorem frozenMatrix_step_iff {x : X} (γ : Path (M.point x) (M.point z)) (p : ℤ) (v : Vec D.s) :
    (D.frozenMatrix B).mulVec v ∈ step B.frozen.endomorphisms.label (B.frozen.endomorphisms.transportedFrame γ).val p ↔
      v ∈ step D.moving.label (D.moving.variation.transportedFrame γ).val p :=
  WeightZeroMap.injective_step_iff (fun _ ht => D.frozenMatrix_transported_torus B γ ht)
    (D.moving.variation.transportedFrame γ).property (B.frozen.endomorphisms.transportedFrame γ).property
    (D.frozenMatrix_injective B) p v

theorem frozenMatrix_range :
    (D.frozenMatrix B).mulVecLin.range = B.frozen.monodromySpace z := by
  ext v
  change (∃ u, (D.frozenMatrix B).mulVec u = v) ↔ _
  rw [← pack_unpack v, monodromySpace, pack_mem_lieSubspace]
  change _ ↔ unpack v ∈ lieSpace (B.frozen.rational_algebraicMonodromy z)
  rw [← D.frozenAction_range]
  constructor
  · rintro ⟨u,hu⟩
    rw [D.frozenMatrix_mulVec] at hu
    exact ⟨u, (unpackEquiv B.s).symm.injective hu⟩
  rintro ⟨u,hu⟩
  exact ⟨u,by rw [D.frozenMatrix_mulVec,hu]⟩

theorem frozen_subobject : B.frozen.endomorphisms.LocalHodgeSubobject D.moving.variation := by
  refine B.frozen.endomorphisms.subobject_of_transported D.moving.variation rfl hs z (D.frozenMatrix B)
    ?_ (D.frozenMatrix_injective B) ?_
  · obtain ⟨P,he⟩ := D.frozenMatrix_integral B
    intro σ
    rw [← he]
    ext i j
    exact map_intCast σ (P i j)
  exact fun _ γ _ ht => D.frozenMatrix_transported_torus B γ ht

end ZilberPink.Coordinates.Variation.MonodromySplit
