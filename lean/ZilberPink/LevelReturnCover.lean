import ZilberPink.RiemannTowerEquiv
import ZilberPink.RiemannFieldArrow
import ZilberPink.SheetReturnsAtlas

/-!
# Coordinates on the kernel cover of a curve
-/

namespace ZilberPink.RiemannCover.Model.Tower

open Set Function Trace SheetReturns
open scoped Topology
noncomputable section

variable {P : Finset ℂ} {n : ℕ} {M : Model P n} {x : M.Ω}
    (L : Tower M x) {H : Type} [Group H] {ρ : M.fundamental x →* H}

def fiberAtMark : L.above ≃ ↥(L.A.map ⁻¹' {x}) where
  toFun z := ⟨z.val.val,congrArg Subtype.val z.property⟩
  invFun z := ⟨⟨z.val,(L.A.proj z.val).symm.trans (congrArg M.π z.property)⟩,Subtype.ext z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [PathConnectedSpace M.Ω]

def fiberLabel (h : L.Realizes ρ) (z : M.Ω) : ↥(L.A.map ⁻¹' {z}) ≃ ρ.range :=
  let γ := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath z x)
  (Equiv.ofBijective (L.cover.monodromy γ) (L.cover.monodromy_bijective γ)).trans
    (L.fiberAtMark.symm.trans (Equiv.ofBijective _ (L.label_bijective h)))

def coordinates : Fin (n+1) → Fin (L.d+n+1) := Fin.cons 0 (fun i => (Fin.natAdd L.d i).succ)

omit [PathConnectedSpace M.Ω] in
theorem proj_coordinates (z : L.N.Ω) : M.F.pos (L.A.map z) = L.A.joint.pos z ∘ L.coordinates := by
  funext i
  induction i using Fin.cases with
  | zero => exact congrArg Subtype.val (L.A.proj z)
  | succ i =>
    simp only [Function.comp_apply,coordinates,Fin.cons_succ]
    change M.F.v _ i = Fin.append _ (M.F.v _) (Fin.natAdd _ i)
    rw [Fin.append_right]

def coordinateCover [Finite H] (h : L.Realizes ρ) : CoordinateCover L.coordinates (Nat.card ρ.range) := by
  let a := L.A.joint.affineEquiv
  let b := M.F.affineEquiv
  let f := b ∘ L.A.map ∘ a.symm
  have hc : IsCoveringMap f := (L.cover.comp_homeomorph a.symm).homeomorph_comp b
  have hproj (y) : (f y).val = y.val ∘ L.coordinates := by
    obtain ⟨z,rfl⟩ := a.surjective y
    simp only [f,Function.comp_apply,Homeomorph.symm_apply_apply]
    exact L.proj_coordinates z
  have ht (y : M.F.affine) : Nonempty (↥(f ⁻¹' {y}) ≃ ρ.range) := by
    have he (z) : f z = y ↔ L.A.map (a.symm z) = b.symm y := by
      change b (L.A.map (a.symm z)) = y ↔ _
      exact b.toEquiv.eq_symm_apply.symm
    let e : ↥(f ⁻¹' {y}) ≃ ↥(L.A.map ⁻¹' {b.symm y}) := a.symm.toEquiv.subtypeEquiv he
    exact ⟨e.trans (L.fiberLabel h _)⟩
  refine ⟨M.F.affine,L.A.joint.affine,f,hproj,hc,fun y => ?_,fun y => ?_,fun y => ?_⟩
  · let z := (ht y).some.symm 1
    exact ⟨z.val,z.property⟩
  · haveI : Finite ↥(f ⁻¹' {y}) := Finite.of_injective _ (ht y).some.injective
    exact toFinite _
  exact (Nat.card_congr (ht y).some).le

end
end ZilberPink.RiemannCover.Model.Tower
