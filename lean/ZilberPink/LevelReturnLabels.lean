import ZilberPink.LevelReturnIdentity
import ZilberPink.LevelReturnBudget

/-!
# Simultaneous packets on every sheet above a nonconstant curve branch
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Coordinates Filter Metric Separation DiskMoments DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q a : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}
open SheetReturns ArithmeticPiece HodgeSum Set Function RiemannCover LevelReturn MvPolynomial
namespace FineSheet

variable {N : MaximalSystem L u x} {j : Fin (dimension N.s) ↪ Fin n} {R : ℝ}
    (F : N.FineSheet a j R) {T : Finset ℂ} (M : Model T q) [ConnectedSpace M.Ω]
    {π : Fin n → Fin (q+1)} {b : ℕ} (C : CoordinateCover π b)
    {S : Set (Vec n)} (hv : MapsTo (fun v => v ∘ id) S C.base)
    (hb : MapsTo F.lift (ball (x a ∘ j) R) (C.pullCoords hv).base)

theorem arithmeticLabels_curve (hC : C.total = M.F.affine) (hd : 0 < dimension N.s) (E : CoeffField)
    (i : F.labels (C.pullCoords hv) hb) : F.arithmeticLabels hb E i = univ := by
  let D := C.pullCoords hv
  let V := fun z : M.Ω => Fin.append (M.F.pos z ∘ π) (M.F.pos z)
  let w : D.total → M.F.affine := fun t => ⟨right t.val,hC ▸ t.property.2.1⟩
  let l : D.total → M.Ω := M.F.affineEquiv.symm ∘ w
  have hl : Continuous l := by
    have h : Continuous (fun t : D.total => right t.val) := continuous_pi fun i =>
      (continuous_apply (Fin.natAdd n i)).comp continuous_subtype_val
    exact M.F.affineEquiv.symm.continuous.comp (h.subtype_mk _)
  have he (t : D.total) : V (l t) = t.val := by
    have hh : M.F.pos (l t) = right t.val := congrArg Subtype.val (M.F.affineEquiv.apply_symm_apply (w t))
    unfold V
    rw [hh]
    exact ext_vec ((left_append ..).trans t.property.2.2) (right_append ..)
  have hdV (s) : M.S.Controlled (fun z => V z s) := by
    induction s using Fin.addCases with
    | left s => simpa only [V,Fin.append_left,comp_apply] using M.F.controlled_pos (π s)
    | right s => simpa only [V,Fin.append_right] using M.F.controlled_pos s
  let t : ball (x a ∘ j) R := ⟨_,mem_ball_self F.pos⟩
  have hh (i k : F.labels D hb) : localIdeal E D.total (F.atCenter hb i).val ≤ localIdeal E D.total (F.atCenter hb k).val := by
    intro p hp
    let f := fun z => eval (V z) (MvPolynomial.map (algebraMap E ℂ) p)
    have hf : M.S.Controlled f := Sheets.Controlled.polynomial hdV _
    have hi : Injective (l ∘ i.val) := by
      intro a b h
      have h' : i.val a = i.val b := Subtype.ext ((he _).symm.trans ((congrArg V h).trans (he _)))
      apply (F.chart_embedding D hb).injective
      exact (congrFun i.2 a).symm.trans ((congrArg D.p h').trans (congrFun i.2 b))
    have h : ∀ z, f z = 0 := by
      refine controlled_zero M hf (hl.comp i.val.continuous).continuousAt ((ball_accumulates hd t).mono fun _ h => hi.ne h) ?_
      have ht : ∀ᶠ v in 𝓝 ((i.val t).val), v ∈ D.total → eval₂ (algebraMap E ℂ) v p = 0 := eventually_nhdsWithin_iff.mp hp
      filter_upwards [((continuous_subtype_val.comp i.val.continuous).tendsto t).eventually ht] with s hs
      change MvPolynomial.eval (V (l (i.val s))) _ = 0
      rw [he,eval_map]
      exact hs (i.val s).property
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hz := h (l ⟨v,hv⟩)
    dsimp only [f] at hz
    rw [he,eval_map] at hz
    exact hz
  exact eq_univ_of_forall fun k => le_antisymm (hh k i) (hh i k)

theorem saving_every_label {b q : ℕ} {π : Fin n → Fin q} {D : CoordinateCover π b}
    (h : MapsTo F.lift (ball (x a ∘ j) R) D.base) {E : CoeffField} {U : Set (Vec (dimension N.s))}
    {A B : ℝ} {i : F.labels D h} (he : F.arithmeticLabels h E i = univ) (hs : F.LevelSaving h E U A B i) :
    F.DiskSaving E (F.sheets D h) π U 1 A B i := by
  obtain ⟨P,d,t,hp,hπ,hc,hm⟩ := hs
  exact ⟨P,d,t,hp,hπ,hc,fun J _ hJ k => hm J hJ ⟨k,by rw [he]; trivial⟩⟩

end FineSheet
end
end ZilberPink.Precision.Locus.MaximalSystem
