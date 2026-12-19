import ZilberPink.YRFrozenFiltration
import ZilberPink.YRConjugate

/-!
# Comparison of recovered Betti systems

An identification conjugating finite-index frozen monodromy
images induces a Lie isomorphism of the moving fibers. It
respects any pair of loop actions or transported flags
matched by the given identification.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Set Arithmetic EndHodge

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z) (B : D.moving.variation.SquareSpan z hs)

theorem frozenAction_endFiltration {x : X} (γ : Path (M.point x) (M.point z)) (p : ℤ) (v : Vec D.s) :
    D.frozenAction B v ∈ endFiltration B.frozen.label (B.frozen.transportedFrame γ).val p ↔
      v ∈ step D.moving.label (D.moving.variation.transportedFrame γ).val p := by
  have h := D.frozenMatrix_step_iff B γ p v
  have he : (B.frozen.endomorphisms.transportedFrame γ).val = action (B.frozen.transportedFrame γ).val := by
    change (B.frozen.endomorphisms.transportChange γ).l * action (B.frozen.H x x) =
      action ((B.frozen.transportChange γ).l * B.frozen.H x x)
    rw [end_transport, action_mul]
  rw [he, D.frozenMatrix_mulVec] at h
  change pack (D.frozenAction B v) ∈ step (EndHodge.label B.frozen.label) (action (B.frozen.transportedFrame γ).val) p ↔ _ at h
  rwa [EndHodge.step_iff (B.frozen.transportedFrame γ).property, unpack_pack] at h

theorem frozenAction_loop (γ : Path (M.point z) (M.point z)) (v : Vec D.s) :
    D.frozenAction B ((D.moving.variation.transportChange γ).l.mulVec v) =
      (B.frozen.transportChange γ).l * D.frozenAction B v * (B.frozen.transportChange γ.symm).l := by
  rw [transportChange_symm_l, ← Matrix.inv_eq_right_inv (B.frozen.transportChange γ).lv]
  have h := congrArg (fun T : Matrix (Fin (B.s * B.s)) (Fin D.s) ℂ => unpack (T.mulVec v))
    (D.frozenMatrix_loop B γ)
  dsimp only at h
  rwa [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, D.frozenMatrix_mulVec, D.frozenMatrix_mulVec,
    end_transport, action, unpack_mulVec, unpack_pack, unpack_pack] at h

variable {Y : Type} [TopologicalSpace Y] [IrreducibleSpace Y] {m t : ℕ}
    {N : ProjectiveModel Y m} {W : Variation N t} {ht : N.Smooth} {w : Y}
    (E : W.MonodromySplit ht w) (C : E.moving.variation.SquareSpan w ht)

def Recovers (f : Vec B.s ≃ₗ[ℂ] Vec C.s) (g : Vec D.s ≃ₗ[ℂ] Vec E.s) : Prop :=
  ∀ v, E.frozenAction C (g v) = frameConj f (D.frozenAction B v)

theorem existsUnique_recovery (f : Vec B.s ≃ₗ[ℂ] Vec C.s)
    {Δ : Subgroup (RationalChange B.s)} {Λ : Subgroup (RationalChange C.s)}
    (hd : Δ ≤ B.frozen.monodromyGroup z) (hi : Δ.relIndex (B.frozen.monodromyGroup z) ≠ 0)
    (he : Λ ≤ C.frozen.monodromyGroup w) (hj : Λ.relIndex (C.frozen.monodromyGroup w) ≠ 0)
    (hf : frameConj f '' (RationalChange.l '' (Δ : Set (RationalChange B.s))) =
      RationalChange.l '' (Λ : Set (RationalChange C.s))) :
    ∃! g, D.Recovers B E C f g := by
  let a := LinearEquiv.ofInjective (D.frozenAction B) (D.frozenAction_injective B)
  let b := LinearEquiv.ofInjective (E.frozenAction C) (E.frozenAction_injective C)
  have hh : (D.frozenAction B).range.map (frameConj f).toLinearEquiv.toLinearMap = (E.frozenAction C).range := by
    rw [D.frozenAction_range_finiteIndex B hd hi, E.frozenAction_range_finiteIndex C he hj]
    exact map_lie_matrixClosure _ hf
  let c := (frameConj f).toLinearEquiv.ofSubmodules _ _ hh
  let g := a.trans (c.trans b.symm)
  have hg : D.Recovers B E C f g := by
    intro v
    change (b (b.symm (c (a v)))).val = _
    rw [b.apply_symm_apply]
    rfl
  refine ⟨g,hg,fun u hu => LinearEquiv.ext fun v => ?_⟩
  exact E.frozenAction_injective C ((hu v).trans (hg v).symm)

variable {D B E C} {f : Vec B.s ≃ₗ[ℂ] Vec C.s} {g : Vec D.s ≃ₗ[ℂ] Vec E.s}
    (h : D.Recovers B E C f g)

include h

theorem Recovers.bracket (x y : Vec D.s) : g (D.E.br ℂ x y) = E.E.br ℂ (g x) (g y) := by
  apply E.frozenAction_injective C
  rw [h _, D.frozenAction_br, map_sub, map_mul, map_mul, E.frozenAction_br, h x, h y]

theorem Recovers.step_iff {x : X} {y : Y} (γ : Path (M.point x) (M.point z)) (δ : Path (N.point y) (N.point w))
    (hf : ∀ p v, f v ∈ step C.frozen.label (C.frozen.transportedFrame δ).val p ↔
      v ∈ step B.frozen.label (B.frozen.transportedFrame γ).val p) (p : ℤ) (v : Vec D.s) :
    g v ∈ step E.moving.label (E.moving.variation.transportedFrame δ).val p ↔
      v ∈ step D.moving.label (D.moving.variation.transportedFrame γ).val p := by
  rw [← D.frozenAction_endFiltration B, ← E.frozenAction_endFiltration C, h v]
  exact frameConj_endFiltration f hf p _

theorem Recovers.intertwines (γ : Path (M.point z) (M.point z)) (δ : Path (N.point w) (N.point w))
    (hf : frameConj f (B.frozen.transportChange γ).l = (C.frozen.transportChange δ).l) (v : Vec D.s) :
    g ((D.moving.variation.transportChange γ).l.mulVec v) = (E.moving.variation.transportChange δ).l.mulVec (g v) := by
  have hi : frameConj f (B.frozen.transportChange γ.symm).l = (C.frozen.transportChange δ.symm).l := by
    rw [transportChange_symm_l, transportChange_symm_l]
    calc
      _ = (C.frozen.transportChange δ).v * (C.frozen.transportChange δ).l *
        frameConj f (B.frozen.transportChange γ).v := by rw [(C.frozen.transportChange δ).vl,one_mul]
      _ = _ := by rw [mul_assoc, ← hf, ← map_mul, (B.frozen.transportChange γ).lv,map_one,mul_one]
  apply E.frozenAction_injective C
  rw [h _, D.frozenAction_loop, map_mul, map_mul, hf, hi, E.frozenAction_loop, h v]

end ZilberPink.Coordinates.Variation.MonodromySplit
