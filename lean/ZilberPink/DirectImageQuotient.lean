import ZilberPink.AAITransport
import ZilberPink.MTDirectQuotient

/-!
# Recover the original filtration as a local Hodge quotient of the direct image
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace DirectImage

open Segre
variable {q r : ℕ}

def projection (i : Fin q) : MTQuotient (q*r) r :=
  MTQuotient.byIndex ⟨index i,fun _ _ h => congrArg Prod.snd (finProdFinEquiv.injective h)⟩

theorem torus_diag (w : ℤ) (a : Fin r → ℤ) (B : Fin q → Mat r) (hB : ∀ i, (B i).det ≠ 0) (z : ℂ) :
    torusOperator w (labels a q) (diag B) z = diag (fun i => torusOperator w a (B i) z) := by
  symm
  apply (torusOperator_iff w _ _ (diag_det_ne hB) z _).mpr
  intro x y
  obtain ⟨i,b,rfl⟩ := all_index x
  obtain ⟨j,c,rfl⟩ := all_index y
  simp only [diag_mul,diag_apply,labels_index]
  by_cases h : i = j
  · simp only [if_pos h]
    exact (torusOperator_iff w a _ (hB i) z _).mp rfl b c
  simp only [if_neg h,zero_mul]

theorem projection_compatible (w : ℤ) (a : Fin r → ℤ) (B : Fin q → Mat r) (hB : ∀ i, (B i).det ≠ 0)
    (i : Fin q) : (projection i).Compatible w (labels a q) (diag B) a (B i) := by
  intro z _
  rw [torus_diag _ _ _ hB]
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,projection,
    MTQuotient.byIndex_mulVec,MTQuotient.byIndex_mulVec]
  exact slot_diag (fun j => torusOperator w a (B j) z) v i

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {m n : ℕ}
    {M : ProjectiveModel X m} {N : ProjectiveModel Y n} {f : X → Y} {hf : M.RegularInCharts N f}

/-- The marked sheet is locally the identity section over the source.
No global numbering of the sheets is assumed. -/
theorem Charts.quotient (C : Charts hf q) (V : Variation M r) :
    ((C.push V).pullback hf).LocalHodgeQuotient V := by
  let W := (C.push V).pullback hf
  refine ⟨rfl,fun x => ⟨x,x,projection (C.mark x),?_⟩⟩
  refine ((W.openPatch x x (W.covers x)).and (C.branch_near x)).mono fun y hy => ?_
  have h := hy.1.2 (C.mark x)
  rw [C.center_mark,hy.2] at h
  refine ⟨hy.1,h,?_⟩
  let T := fun i => V.H (C.center (f x) i) (C.branch (f x) i (f y))
  have ht : T (C.mark x) = V.H x y := by simp only [T,C.center_mark,hy.2]
  rw [← ht]
  exact projection_compatible V.weight V.label T (fun i => (V.polarized _ _ (hy.1.2 i)).basis) _

end DirectImage
end
end ZilberPink.Coordinates
