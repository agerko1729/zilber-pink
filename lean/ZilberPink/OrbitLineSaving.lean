import ZilberPink.OrbitLineWitness
import ZilberPink.OrbitLineMass

/-!
# A return on every sheet from conjugate line parameters
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Coordinates Filter Metric Separation DiskMoments DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q a : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}
open SheetReturns LineApprox.LocalPacket.Cluster
variable {N : MaximalSystem L u x} {j : Fin (dimension N.s) ↪ Fin n} {R : ℝ}
    {π : Fin n → Fin q} {b c : ℕ} {E : CoeffField} {P : PrimeChart.Spec q} {C : CoordinateCover π b}

theorem FineSheet.saving_of_line [NumberField E] (F : N.FineSheet a j (fineRadius u κ a))
    (hd : dimension N.s = 1) (i : Fin (dimension N.s))
    (hb : Set.MapsTo F.lift (ball (x a ∘ j) (fineRadius u κ a)) C.base) (h : C.OverField E P)
    {ε : ℝ} {S : Finset ℂ} (hs : F.CoverSaving i ε E (lineFiber C (π (j i))) S)
    {U : Set (Vec (dimension N.s))} (hu : ∀ z ∈ S, (fun _ => z) ∈ U) (i₀ : F.labels C hb) :
    F.DiskSaving E (F.sheets C hb) π U b (fineScale u ε a) ((fineScale u κ a)^(1-ε)) i₀ := by
  let T := fun l => {v ∈ F.liftedHits π (F.sheets C hb) l | v ∘ π ∘ j ∈ U}
  have hl (l : F.labels C hb) (z : ℂ) (hz : z ∈ S) :
      ∃ v ∈ lineFiber C (π (j i)) z ∩ T l, v ∘ π = F.lineLift z := by
    have hv := FineSheet.line_mem hd i (hs.2 z hz).1
    let t : ball (x a ∘ j) (fineRadius u κ a) := ⟨fun _ => z,hv⟩
    let v := (l.val t).val
    have hp : v ∘ π = F.lineLift z := F.label_projects hb l t
    have hp' : v ∘ π ∘ j = fun _ => z := (congrArg (fun w => w ∘ j) hp).trans (F.projects _ hv)
    exact ⟨v,⟨⟨(l.val t).property,congrFun hp' i⟩,⟨⟨t,rfl⟩,by rw [hp']; exact hp⟩,hp'.symm ▸ hu z hz⟩,hp⟩
  obtain ⟨z,hz⟩ := hs.1
  obtain ⟨-,_,d,H,hH,hm⟩ := hs.2 z hz
  obtain ⟨v,⟨hv,hv'⟩,he⟩ := hl i₀ z hz
  have ht := hm v hv b (he ▸ h.fiberBound hv.1 z)
  have hK : 0 ≤ (fineScale u κ a)^(1-ε) := by unfold fineScale; positivity
  obtain ⟨A,hA,hh⟩ := ht.point hK
  rw [← hA] at he hv'
  refine ⟨A,d,H,hv'.1,hv'.2,he.symm ▸ hH,fun K _ hK l => hh K hK (T l) fun t ht => ?_⟩
  obtain ⟨w,hw,-⟩ := hl l t ht
  exact ⟨w,hw⟩

end
end ZilberPink.Precision.Locus.MaximalSystem
