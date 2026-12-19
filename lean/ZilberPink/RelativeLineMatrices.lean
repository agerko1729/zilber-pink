import ZilberPink.RelativeLineLoops
import ZilberPink.AAHOrder
import ZilberPink.YPLine

/-!
# Recovering the integral representation on a marked plane

A based identification that keeps the complex coordinate
identifies the loop matrices themselves, and the variation
on the marked fiber keeps its period rank.
-/

namespace ZilberPink.Coordinates.AffineLine

open PathCover Function
noncomputable section

variable {P Q : Finset ℂ} {r : ℕ} (V : Variation (model P) r) (x : Space P)

theorem exists_marked_matrices (e : (model P).Points ≃ₜ punctured Q) (w : punctured Q)
    (hc : e ((model P).point x) = w) (hP : Q = P) (he : ∀ t, (e t).val = coord ((model P).value t)) :
    ∃ W : Variation (model Q) r, W.data.p (whole (Space Q)) = V.data.p (whole (Space P)) ∧
      ∀ a, W.loopMatrices (classicalLine Q) w a =
        (V.integerPiMatrices x ((basedEquiv e hc).symm a)).map (Int.castRingHom ℂ) := by
  subst Q
  have hh : e = (classicalLine P).symm := Homeomorph.ext fun t => Subtype.ext (he t)
  subst e
  subst w
  refine ⟨V,rfl,?_⟩
  let z := (model P).point x
  let f := classicalLine P
  let m := basedEquiv f.symm (show f.symm z = f.symm z from rfl)
  intro a
  change V.loopMatrices f (f.symm z) a = (V.integerPiMatrices x (m.symm a)).map (Int.castRingHom ℂ)
  obtain ⟨b,rfl⟩ := m.surjective a
  rw [m.symm_apply_apply,V.integerPiMatrices_cast]
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective b.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = b at hγ
  subst b
  let u : C((model P).Points,punctured P) := ⟨f.symm,f.symm.continuous⟩
  change V.loopMatrices f (f.symm z)
      (FundamentalGroup.mapOfEq u rfl (.fromPath (Path.Homotopic.Quotient.mk γ))) = _
  rw [FundamentalGroup.mapOfEq_apply,V.loopMatrices_path]
  rfl

end
end ZilberPink.Coordinates.AffineLine
