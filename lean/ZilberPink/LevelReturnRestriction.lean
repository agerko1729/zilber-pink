import ZilberPink.LevelReturnPull

/-!
# Projecting packets from a pulled back cover to its original coordinates
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Coordinates Filter Metric Separation DiskMoments DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q a : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}
open Set HodgeSum SheetReturns
namespace FineSheet

variable {N : MaximalSystem L u x} {j : Fin (dimension N.s) ↪ Fin n} {R : ℝ}
    (F : N.FineSheet a j R) {π : Fin n → Fin q} {b : ℕ} (C : CoordinateCover π b)
    {S : Set (Vec n)} (hv : MapsTo (fun v => v ∘ id) S C.base)
    (hb : MapsTo F.lift (ball (x a ∘ j) R) (C.pullCoords hv).base)
    (hc : MapsTo F.lift (ball (x a ∘ j) R) C.base)

def liftLabel (i : F.labels C hc) : F.labels (C.pullCoords hv) hb := by
  let U := ball (x a ∘ j) R
  let D := C.pullCoords hv
  let l := fun t : U => C.point hv (hb t.property) (i.val t) (F.label_projects hc i t)
  have hl : Continuous l := by
    apply Continuous.subtype_mk
    change Continuous (fun t : U => Fin.append (F.lift t.val) (i.val t).val)
    refine continuous_pi fun s => ?_
    induction s using Fin.addCases with
    | left s =>
      simp only [Fin.append_left]
      exact (continuous_apply s).comp (continuousOn_iff_continuous_restrict.mp F.analytic.continuousOn)
    | right s =>
      simp only [Fin.append_right]
      exact (continuous_apply s).comp (continuous_subtype_val.comp i.val.continuous)
  exact ⟨⟨l,hl⟩,funext fun t => Subtype.ext ((D.projects _).trans (C.point_projects hv (hb t.property) (i.val t) (F.label_projects hc i t)))⟩

theorem project_hit (i : F.labels C hc) {v : Vec (n+q)}
    (h : v ∈ F.liftedHits (Fin.castAdd q) (F.sheets (C.pullCoords hv) hb) (F.liftLabel C hv hb hc i)) :
    right v ∈ F.liftedHits π (F.sheets C hc) i ∧ right v ∘ π = v ∘ Fin.castAdd q := by
  obtain ⟨⟨t,rfl⟩,ht⟩ := h
  let z := (F.liftLabel C hv hb hc i).val t
  have hp : right z.val ∘ π = z.val ∘ Fin.castAdd q := z.property.2.2
  refine ⟨⟨⟨t,(right_append (F.lift t.val) (i.val t).val).symm⟩,?_⟩,hp⟩
  change right z.val ∘ π = F.lift ((right z.val ∘ π) ∘ j)
  rw [hp]
  exact ht

theorem project_saving {E : CoeffField} {U : Set (Vec (dimension N.s))} {A B : ℝ} (hB : 0 ≤ B) (i : F.labels C hc)
    (h : F.DiskSaving E (F.sheets (C.pullCoords hv) hb) (Fin.castAdd q) U 1 A B (F.liftLabel C hv hb hc i)) :
    F.DiskSaving E (F.sheets C hc) π U 1 A B i := by
  obtain ⟨P,d,h,hp,hU,hcost,hm⟩ := h
  let Q : Point E q := ⟨P.field,P.number,P.level,P.coord ∘ Fin.natAdd n⟩
  obtain ⟨hQ,he⟩ := F.project_hit C hv hb hc i hp
  change Q.val ∘ π = P.val ∘ Fin.castAdd q at he
  refine ⟨Q,d,h,hQ,?_,he.symm ▸ hcost,fun J _ hJ k => ?_⟩
  · change (Q.val ∘ π) ∘ j ∈ U
    rw [he]
    exact hU
  let t := F.liftLabel C hv hb hc k
  let W := {v ∈ F.liftedHits π (F.sheets C hc) k | v ∘ π ∘ j ∈ U}
  let V := {v ∈ F.liftedHits (Fin.castAdd q) (F.sheets (C.pullCoords hv) hb) t | v ∘ Fin.castAdd q ∘ j ∈ U}
  have hsub : V ⊆ right ⁻¹' W := by
    rintro v ⟨h₁,h₂⟩
    obtain ⟨h₁,h₃⟩ := F.project_hit C hv hb hc k h₁
    exact ⟨h₁,show (right v ∘ π) ∘ j ∈ U by rw [h₃]; exact h₂⟩
  have heq : P.mass hJ (right ⁻¹' W) = Q.mass hJ W := rfl
  have hle : P.mass hJ V ≤ Q.mass hJ W := (BoxHilbert.mass_mono P hJ hsub).trans_eq heq
  exact ⟨(hm J hJ t).1.trans_le hle,(hm J hJ t).2.trans (mul_le_mul_of_nonneg_left hle (by positivity))⟩

end FineSheet
end
end ZilberPink.Precision.Locus.MaximalSystem
