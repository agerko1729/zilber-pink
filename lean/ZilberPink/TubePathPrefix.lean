import ZilberPink.ClosedFamilyContinuityRoute

/-!
# Changing the path of reverse transport by a loop
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover AffineLine Path.Homotopic.Quotient
namespace ClosedFamily

variable {P : Finset ℂ} {r : ℕ} {x y : punctured P} (W : Variation (model P) r)

theorem along_prefix (a : Path x x) (δ : Path x y) :
    W.loopMatrices (classicalLine P) x (.fromPath (mk a)) * along W (a.trans δ) = along W δ := by
  let α := a.map (classicalLine P).continuous
  let β := δ.map (classicalLine P).continuous
  rw [along_eq,along_eq,Path.map_trans]
  change (W.transportChange α).l * ((W.transportChange (α.trans β).symm).l * _) =
    (W.transportChange β.symm).l * _
  have ht : W.transportChange (α.trans β) = W.transportChange β * W.transportChange α :=
    W.transportChange_trans α β
  rw [W.transportChange_symm,ht,mul_inv_rev,← mul_assoc,← RationalChange.mul_l,mul_inv_cancel_left,
    W.transportChange_symm]

theorem along_switch (γ δ : Path x y) :
    W.loopMatrices (classicalLine P) x (.fromPath (mk (γ.trans δ.symm))) * along W γ = along W δ := by
  have ht : route ((γ.trans δ.symm).trans δ) = route γ := by
    let f := classicalLine P
    have hh : mk (((γ.trans δ.symm).trans δ).map f.continuous) = mk (γ.map f.continuous) := by
      rw [Path.map_trans,Path.map_trans,← Path.map_symm,mk_trans,mk_trans,mk_symm,
        trans_assoc,symm_trans,trans_refl]
    exact congrArg (PathCover.Total.mk _) hh
  have he := along_prefix W (γ.trans δ.symm) δ
  rwa [along,ht] at he

end ClosedFamily
end
end ZilberPink.Coordinates
