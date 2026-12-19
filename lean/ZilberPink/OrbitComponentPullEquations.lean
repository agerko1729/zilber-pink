import ZilberPink.OrbitComponentPiece
import ZilberPink.OrbitComponentPull

/-!
# Arithmetic pullbacks of finite coverings along rational maps
-/

namespace ZilberPink.SheetReturns

open Coordinates Set Filter Separation Precision.DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q : ℕ} {π : Fin n → Fin q} {b : ℕ}
open MvPolynomial HodgeSum

namespace CoordinateCover
variable {C : CoordinateCover π b} {m : ℕ} {E : CoeffField} {S : Set (Vec m)} {f : Vec m → Vec n}

theorem arithmetic_pullTotal (hS : ArithmeticPiece E S) (hC : ArithmeticPiece E C.total)
    (p d : Fin n → Affine.Poly E m)
    (hf : ∀ x ∈ S, ∀ i, eval₂ (algebraMap E ℂ) x (d i) ≠ 0 ∧
      f x i = eval₂ (algebraMap E ℂ) x (p i) / eval₂ (algebraMap E ℂ) x (d i)) :
    ArithmeticPiece E (C.pullTotal S f) := by
  let e := fun i => X (Fin.natAdd m (π i)) * rename (Fin.castAdd q) (d i) - rename (Fin.castAdd q) (p i)
  let V := {v : Vec (m+q) | ∀ i, eval₂ (algebraMap E ℂ) v (e i) = 0}
  have hV : ArithmeticPiece E V := ArithmeticPiece.closed e
  have he (v : Vec (m+q)) (h : left v ∈ S) : right v ∘ π = f (left v) ↔ v ∈ V := by
    rw [funext_iff]
    refine forall_congr' fun i => ?_
    simp only [e,eval₂_sub,eval₂_mul,eval₂_X,eval₂_rename,sub_eq_zero]
    rw [(hf _ h i).2,eq_div_iff (hf _ h i).1]
    rfl
  have ht : C.pullTotal S f = {v : Vec (m+q) | left v ∈ S} ∩ {v | right v ∈ C.total} ∩ V := by
    ext v
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,(he _ h.1).mp h.2.2⟩,fun h => ⟨h.1.1,h.1.2,(he _ h.1.1).mpr h.2⟩⟩
  rw [ht]
  exact ((hS.preimage (Fin.castAdd q)).inter (hC.preimage (Fin.natAdd m))).inter hV

theorem arithmetic_pullCoords (hS : ArithmeticPiece E S) (hC : ArithmeticPiece E C.total)
    (ι : Fin n → Fin m) : ArithmeticPiece E (C.pullTotal S (fun x => x ∘ ι)) :=
  arithmetic_pullTotal hS hC (fun i => X (ι i)) (fun _ => 1) (by simp)

end CoordinateCover
end
end ZilberPink.SheetReturns
