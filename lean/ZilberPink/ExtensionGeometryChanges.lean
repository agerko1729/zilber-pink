import ZilberPink.ExtensionGeometryBoundary
import ZilberPink.ExtensionGeometryOverlap

/-!
# The integral transition matrices on the compactification

On the original base, retain even the unused entries
of the original atlas off overlaps.
-/

namespace ZilberPink.Coordinates.Variation.TrivialLocalMonodromy

open Filter Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {U : Set X} [Nonempty U] {ho : IsOpen U} {V : Variation (M.restrictOpen ho) r}
    (h : V.TrivialLocalMonodromy) (hs : M.Smooth)

noncomputable def change (i j x : X) : Matrix (Fin r) (Fin r) ℤ := by
  classical
  exact if h' : i ∈ U ∧ j ∈ U ∧ x ∈ U then V.change ⟨i,h'.1⟩ ⟨j,h'.2.1⟩ ⟨x,h'.2.2⟩
    else fun k l => ⌊(((h.mark hs i).overlap (h.mark hs j) hs x).l k l).re⌋

theorem change_val (i j x : U) : h.change hs i.val j.val x.val = V.change i j x :=
  dif_pos ⟨i.property,j.property,x.property⟩

private theorem overlap_old (i j x : U) (hi : x.val ∈ (V.oldMark i).W) (hj : x.val ∈ (V.oldMark j).W) :
    ((V.oldMark i).overlap (V.oldMark j) hs x.val).l = (V.change i j x).map (Int.castRingHom ℂ) := by
  have hi' := (V.mem_oldMark i x).mp hi
  have hj' := (V.mem_oldMark j x).mp hj
  rw [PunctureMark.overlap_val _ _ hs x hi hj,V.oldMark_mark i x hi',V.oldMark_mark j x hj']
  have he : (V.transition hj' (V.covers x))⁻¹ = V.transition (V.covers x) hj' := by
    apply inv_eq_of_mul_eq_one_right
    rw [V.transition_mul,V.transition_self]
  rw [he,V.transition_mul]
  rfl

theorem cast_change {i j x : X} (hi : x ∈ (h.mark hs i).W) (hj : x ∈ (h.mark hs j).W) :
    (h.change hs i j x).map (Int.castRingHom ℂ) = ((h.mark hs i).overlap (h.mark hs j) hs x).l := by
  classical
  by_cases hu : i ∈ U ∧ j ∈ U ∧ x ∈ U
  · let a : U := ⟨i,hu.1⟩
    let b : U := ⟨j,hu.2.1⟩
    let t : U := ⟨x,hu.2.2⟩
    rw [show h.mark hs i = V.oldMark a from h.mark_val hs a] at hi ⊢
    rw [show h.mark hs j = V.oldMark b from h.mark_val hs b] at hj ⊢
    rw [change,dif_pos hu]
    exact (overlap_old hs a b t hi hj).symm
  rw [change,dif_neg hu]
  let e := (h.mark hs i).overlap (h.mark hs j) hs x
  have he : e.integral := ((h.mark hs i).integral_isometry (h.mark hs j) hs hi hj).1
  ext k l
  obtain ⟨m,hm⟩ := he.1 k l
  change (⌊(e.l k l).re⌋ : ℂ) = e.l k l
  simp [← hm]

theorem cast_injective {A B : Matrix (Fin r) (Fin r) ℤ}
    (h : A.map (Int.castRingHom ℂ) = B.map (Int.castRingHom ℂ)) : A = B :=
  Matrix.ext fun i j => Int.cast_injective (congrArg (fun T : Mat r => T i j) h)

end ZilberPink.Coordinates.Variation.TrivialLocalMonodromy
