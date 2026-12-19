import ZilberPink.OrbitPacketsLabels
import ZilberPink.OrbitPacketsField

/-!
# Lifting simultaneous height approximations to the full covering
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Coordinates Filter Metric Separation DiskMoments DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q a : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}
open SheetReturns
variable {N : MaximalSystem L u x} {j : Fin (dimension N.s) ↪ Fin n} {R : ℝ}
    {π : Fin n → Fin q} {b c : ℕ} {E : CoeffField} {P : PrimeChart.Spec q} {C : CoordinateCover π b}

theorem FineSheet.realizes_overField (F : N.FineSheet a j R)
    (hb : Set.MapsTo F.lift (ball (x a ∘ j) R) C.base) (h : C.OverField E P)
    (hs : F.CoverControl C.base c)
    {U : Set (Vec (dimension N.s))} (ho : IsOpen U) (hn : U.Nonempty) (hr : U ⊆ ball (x a ∘ j) R)
    [NumberField E] (hE : Gaussian.field ≤ E)
    (ht : Affine.HeightSampling E P (π ∘ j)) :
    ∃ e : ℕ, 0 < e ∧ e ≤ b*c*Module.finrank ℚ E ∧
      Realizes E (F.liftedHits π (F.sheets C hb)) (π ∘ j) U e := by
  classical
  obtain ⟨h₁,h₂,-⟩ := F.finite_labels C hb
  have hl (z) (hz : z ∈ U) : ∃ v ∈ Affine.Zeros E P, v ∘ π ∘ j = z := by
    obtain ⟨v,hv,he⟩ := F.label_lifts hb h (Classical.arbitrary _) (hr hz)
    exact ⟨v,hv.1,he⟩
  obtain ⟨K,hK,hf,hd⟩ := Affine.exists_field_zeros E P (π ∘ j) hE ho hn hl (b*c)
    (fun _ hz => hs.count h (hr hz))
  letI := K
  letI := hf
  have := Affine.countable_ring E P
  let i : E := ⟨Complex.I,hE (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))⟩
  choose W hopen htotal hw using fun t : F.labels C hb => h.window (F.chart_embedding C hb).isInducing t
  let V := {v : Vec q | v ∘ π ∈ ball (x a) (32*((1+dimension N.s)*R))}
  have hV : IsOpen V := isOpen_ball.preimage (continuous_pi fun k => continuous_apply (π k))
  rw [mul_comm (b*c)]
  refine ⟨_,Module.finrank_pos,hd,?_⟩
  refine Heights.realizes_of_samples (Affine.up E P) (algebraMap E (Affine.Ring E P)) (Affine.coord E P)
    (π ∘ j) (i:=i) rfl _ (fun t => W t ∩ V) (fun l => (Affine.Projects.point E P hK l).symm)
    (fun t => (hopen t).inter hV) ?_ ?_ (ht K hK hf)
  · intro t z hz θ hθ
    let y : ball (x a ∘ j) R := ⟨z,hr hz⟩
    let v := (t.val y).val
    have hp : v ∘ π = F.lift z := F.label_projects hb t y
    have hp' : v ∘ π ∘ j = z := (congrArg (fun v => v ∘ j) hp).trans (F.projects _ (hr hz))
    obtain ⟨σ,hσ,hc,he⟩ := Affine.Projects.lift_zeros E P hK (h.subset (t.val y).property) θ (hp'.symm ▸ hθ)
    refine ⟨σ,hσ,RingHom.ext hc,?_,(congrArg (fun w => w ∘ π ∘ j) he).trans hp'⟩
    have hv : v ∈ V := by
      change v ∘ π ∈ ball (x a) (32*((1+dimension N.s)*R))
      rw [hp]
      exact F.lift_mem (hr hz)
    exact he.symm ▸ (show v ∈ W t ∩ V from ⟨(hw t y).1,hv⟩)
  intro t σ hσ hv hz
  let v := σ ∘ Affine.coord E P
  have hy : v ∈ Affine.Zeros E P := Affine.map_mem E P σ hσ
  let w : C.total := ⟨v,htotal t ⟨hy,hv.1⟩⟩
  have hm : v ∘ π ∈ C.base := (C.projects w) ▸ (C.p w).property
  have he := (hs.2 _ hm hv.2).symm
  let y : ball (x a ∘ j) R := ⟨v ∘ π ∘ j,hr hz⟩
  exact ⟨⟨y,((hw t y).2 _ ⟨hy,hv.1⟩ he).symm⟩,he⟩

end
end ZilberPink.Precision.Locus.MaximalSystem
