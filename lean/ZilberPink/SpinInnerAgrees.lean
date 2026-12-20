import ZilberPink.FlatFormSteps
import ZilberPink.ReferenceLattice

/-!
# On overlaps, realizations differ locally by a constant rational isometry
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
open scoped Matrix.Norms.Frobenius
open Matrix AffineLine PlaneVariation
variable {r : ℕ} {P : Finset ℂ} {V : Variation (model P) r} {A : ℂ → Mat r}

variable (C : Realization V A)

def Agrees (i : Space P) (t : ℂ) : Prop :=
  ∃ ht : line P t ∈ V.patch i, C.C i t = C.C (line P t) t * (V.transition ht (V.covers _)).v

theorem agrees_near (i : Space P) : ∀ᶠ t in 𝓝 (coord i), Agrees C i t := by
  have hx := (V.openPatch _ _ (V.covers i)).and (C.overlap i)
  have hy := (line_curve P).near (coord_notMem i) (by rw [line_coord];exact hx)
  filter_upwards [hy,P.finite_toSet.isClosed.isOpen_compl.mem_nhds (coord_notMem i)] with t hy ht
  refine ⟨hy.1,?_⟩
  simpa only [coord_line ht] using (hy.2 hy.1).symm

theorem remark_of_agrees {i i' : Space P} {x : ℂ} (hx : x ∉ P)
    (hg : ∀ᶠ t in 𝓝 x, Agrees C i t) (hg' : ∀ᶠ t in 𝓝 x, Agrees C i' t) :
    ∃ e : RationalChange r, (∀ v u, pairing (V.Q i') (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q i) v u) ∧
      C.C i' =ᶠ[𝓝 x] (fun t => C.C i t * e.v) := by
  obtain ⟨hi,_⟩ := hg.self_of_nhds
  obtain ⟨hj,_⟩ := hg'.self_of_nhds
  let e := V.transition hj hi
  refine ⟨e,V.isometry _ _ _ hj hi,?_⟩
  have hl := (line_curve P).near hx (V.locallyConstant _ _ _ hi hj)
  filter_upwards [hg,hg',hl] with t h h' ht
  obtain ⟨hu,he⟩ := h
  obtain ⟨hv,hv'⟩ := h'
  rw [hv',he,Matrix.mul_assoc]
  congr 1
  change (V.change _ _ _).map (Int.castRingHom ℂ) =
    (V.change _ _ _).map (Int.castRingHom ℂ) * (V.change i i' (line P x)).map (Int.castRingHom ℂ)
  rw [←ht,←Matrix.map_mul,V.cocycle _ _ _ _ (V.covers _) hu hv]

end
end ZilberPink.Fuchsian.SpinSquare
