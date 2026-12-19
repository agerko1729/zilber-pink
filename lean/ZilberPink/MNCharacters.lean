import ZilberPink.MNSeparation
import Mathlib.RingTheory.Artinian.Module

/-!
# Equal characters over a field of characteristic zero

For a map of least kernel dimension between semisimple modules,
the kernel admits no nonzero homomorphism to the cokernel.
An action separating these two spaces detects the dimension of
the kernel by trace.
-/

namespace ZilberPink.Arithmetic

variable (K : Type*) {R M N : Type*} [Field K] [Ring R] [Algebra K R]
  [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] [Module K M] [Module K N]
  [IsScalarTower K R M] [IsScalarTower K R N] [Module.Finite K M] [Module.Finite K N]
  [IsSemisimpleModule R M] [IsSemisimpleModule R N]

include K in
omit [Module.Finite K N] in
private theorem exists_maximal_intertwiner :
    ∃ (f : M →ₗ[R] N) (g : N →ₗ[R] M), (∀ x, f (g (f x)) = f x) ∧
      ∀ p : f.ker →ₗ[R] (f.comp g).ker, p = 0 := by
  classical
  let k := fun f : M →ₗ[R] N => (f.restrictScalars K).ker
  obtain ⟨_, ⟨f, rfl⟩, hmin⟩ :=
    (wellFounded_lt (α := Submodule K M)).has_min (Set.range k) ⟨_, ⟨0, rfl⟩⟩
  obtain ⟨g, hg⟩ := exists_inner_inverse f
  refine ⟨f, g, hg, fun p => ?_⟩
  let W := (f.comp g).ker
  obtain ⟨q, hq⟩ :=
    IsSemisimpleModule.extension_property f.ker.subtype Subtype.val_injective p
  let e := f + W.subtype.comp q
  have hle : k e ≤ k f := by
    intro x hx
    change f x + (q x).val = 0 at hx
    change f x = 0
    have hw : f (g (q x).val) = 0 := (q x).property
    simpa only [map_add, hg, hw, add_zero, map_zero] using congrArg (fun y => f (g y)) hx
  have heq : k e = k f := hle.eq_or_lt.resolve_right (hmin _ ⟨e, rfl⟩)
  refine LinearMap.ext fun x => Subtype.ext ?_
  have hx : x.val ∈ k e := heq.symm ▸ (show x.val ∈ k f from x.property)
  change f x.val + (q x.val).val = 0 at hx
  rw [show f x.val = 0 from x.property, zero_add,
    show q x.val = p x from LinearMap.congr_fun hq x] at hx
  exact hx

/-- Finite-dimensional semisimple modules with the same character
are isomorphic over the original field. -/
theorem nonempty_linearEquiv_of_action_trace [CharZero K]
    (h : ∀ a : R, LinearMap.trace K M (Algebra.lsmul K K M a) =
      LinearMap.trace K N (Algebra.lsmul K K N a)) :
    Nonempty (M ≃ₗ[R] N) := by
  classical
  obtain ⟨f, g, hg, hp⟩ := exists_maximal_intertwiner (R := R) (M := M) (N := N) K
  let U := f.ker
  let W := (f.comp g).ker
  haveI : Module.Finite K U :=
    Module.Finite.of_injective (U.subtype.restrictScalars K) Subtype.val_injective
  haveI : Module.Finite K W :=
    Module.Finite.of_injective (W.subtype.restrictScalars K) Subtype.val_injective
  obtain ⟨a, ha, hb⟩ := exists_action_separator K hp
  let F := f.restrictScalars K
  let G := g.restrictScalars K
  let Q := LinearMap.id - G.comp F
  let C := Algebra.lsmul K K M a
  let D := Algebra.lsmul K K N a
  have hU (x : M) : Q x ∈ U := by
    change f (x - g (f x)) = 0
    rw [map_sub, hg, sub_self]
  have hW (y : N) : y - f (g y) ∈ W := by
    change f (g (y - f (g y))) = 0
    rw [map_sub, map_sub, hg, sub_self]
  have hC : C = Q + (C.comp G).comp F := by
    refine LinearMap.ext fun x => ?_
    have hx : a • (x - g (f x)) = x - g (f x) :=
      congrArg Subtype.val (ha ⟨Q x, hU x⟩)
    rw [smul_sub] at hx
    exact sub_eq_iff_eq_add.mp hx
  have hD : D = F.comp (C.comp G) := by
    refine LinearMap.ext fun y => ?_
    change a • y = f (a • g y)
    have hy : a • (y - f (g y)) = 0 :=
      congrArg Subtype.val (hb ⟨_, hW y⟩)
    rw [map_smul, ← sub_eq_zero, ← smul_sub]
    exact hy
  have ht : LinearMap.trace K M Q = 0 := by
    have he : LinearMap.trace K M C = LinearMap.trace K N D := h a
    rw [hC, map_add, LinearMap.trace_comp_comm' F, ← hD] at he
    exact add_eq_right.mp he
  have hid : IsIdempotentElem Q := by
    refine LinearMap.ext fun x => ?_
    change Q x - g (f (Q x)) = Q x
    rw [show f (Q x) = 0 from hU x, map_zero, sub_zero]
  have hproj := (LinearMap.isProj_range_iff_isIdempotentElem Q).mpr hid
  rw [hproj.trace, Nat.cast_eq_zero] at ht
  have hz : Q = 0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp ht)
  have hi : Function.Injective F := by
    apply Function.LeftInverse.injective (g := G)
    intro x
    exact (sub_eq_zero.mp (LinearMap.congr_fun hz x)).symm
  have hd : Module.finrank K M = Module.finrank K N := by
    simpa only [map_one, LinearMap.trace_one, Nat.cast_inj] using h 1
  exact ⟨LinearEquiv.ofBijective f
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩⟩

end ZilberPink.Arithmetic
