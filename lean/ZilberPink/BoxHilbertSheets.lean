import ZilberPink.BoxHilbertBall
import ZilberPink.DiskFineRealization

/-!
# Coarse returns to every designated lift of a moving sheet
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Coordinates Filter Metric Separation DiskMoments DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q a : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}
variable {N : MaximalSystem L u x} {j : Fin (dimension N.s) ↪ Fin n} {R : ℝ}
    {E : CoeffField} {P : PrimeChart.Spec q} {π : Fin n → Fin q} {U : Set (Vec (dimension N.s))}
    {b c : ℕ} {ι : Type}

namespace FineSheet

variable (F : N.FineSheet a j R)

structure Sheets (E : CoeffField) (P : PrimeChart.Spec q) (π : Fin n → Fin q)
    (U : Set (Vec (dimension N.s))) (T : ι → Set (Vec q)) (b : ℕ) : Prop where
  maps : ∀ v ∈ PrimeChart.locus P, v ∘ π ∈ PrimeChart.locus (N.prime a)
  count : ∀ v : Vec n, v ∘ j ∈ U → ∃ s : Finset (Vec q), s.card ≤ b ∧
    ∀ t, Affine.Generic E P t → t ∘ π = v → t ∈ s
  lifts : ∀ i z, z ∈ U → ∃ v ∈ PrimeChart.locus P ∩ T i, v ∘ π = F.lift z

variable {F} {T W : ι → Set (Vec q)}

theorem Cover.sheets (h : F.Cover E P π U T W b) : F.Sheets E P π U T b := by
  refine ⟨h.maps,h.count,fun i z hz => ?_⟩
  obtain ⟨v,⟨hv,hw⟩,he⟩ := h.lifts i z hz
  exact ⟨v,⟨hv,h.inside i _ hz _ ⟨fun _ hf => Affine.eval_ideal E P hv hf,hw⟩ he⟩,he⟩

theorem Sheets.degree (h : F.Sheets E P π U T b) (hU : U ⊆ ball (x a ∘ j) R)
    (hs : N.FiberSupport a j R E c) (i₀ : ι) (z : Vec (dimension N.s)) (hz : z ∈ U) :
    ∃ s : Finset (Vec q), s.card ≤ b*c ∧ ∀ v, Affine.Generic E P v → v ∘ π ∘ j = z → v ∈ s := by
  let V := fun _ : Unit => (Set.univ:Set (Vec q))
  have hg : F.Cover E P π U V V b := by
    refine ⟨h.maps,h.count,fun _ => isOpen_univ,fun _ z hz => ?_,fun _ _ _ _ _ _ => Set.mem_univ _⟩
    obtain ⟨v,hv,he⟩ := h.lifts i₀ z hz
    exact ⟨v,⟨hv.1,Set.mem_univ _⟩,he⟩
  exact hg.degree ⟨_,hz⟩ hU hs _ hz

theorem Sheets.hits (h : F.Sheets E P π U T b) (hU : U ⊆ ball (x a ∘ j) R) (i : ι) (z) (hz : z ∈ U) :
    ∃ v ∈ PrimeChart.locus P ∩ F.liftedHits π T i, v ∘ π ∘ j = z := by
  obtain ⟨v,⟨hv,hw⟩,he⟩ := h.lifts i z hz
  have h' : v ∘ π ∘ j = z := (congrArg (fun w => w ∘ j) he).trans (F.projects z (hU hz))
  exact ⟨v,⟨hv,hw,by rw [h',he]⟩,h'⟩

variable [NumberField E] {p : BoxHilbert.Poly E (dimension N.s)} {m : ℕ}

theorem Sheets.returns (hE : Gaussian.field ≤ E) (hp : p ≠ 0) (hR : 2/(2:ℝ)^m < R)
    (hy : ∀ i, ‖x a (j i)‖ + 1 ≤ (2:ℝ)^m) (hs : N.FiberSupport a j R E c)
    (h : F.Sheets E P π (ball (x a ∘ j) R ∩ BoxHilbert.avoids p) T b) (i₀ : ι) :
    let U := ball (x a ∘ j) R ∩ BoxHilbert.avoids p
    ∃ A : Point E q, A.val ∈ PrimeChart.locus P ∩ F.liftedHits π T i₀ ∧ A.val ∘ π ∘ j ∈ U ∧
      A.heights (π ∘ j) (5*m+13) ∧
      ∀ (K : CoeffField) [NumberField K] (hK : A.field ≤ K) (i : ι),
        1 ≤ A.mass hK {v ∈ F.liftedHits π T i | v ∘ π ∘ j ∈ U} * (Module.finrank ℚ E * (b*c) : ℕ) := by
  have h' := h.hits Set.inter_subset_left
  obtain ⟨A,hA,hπ,hc,hm⟩ := BoxHilbert.ball_returns P (π ∘ j) hE hp hR hy (b*c)
    (h.degree Set.inter_subset_left hs i₀) _ (h' i₀)
  exact ⟨A,hA,hπ,hc,fun K _ hK i => hm K hK _ (h' i)⟩

end FineSheet
end
end ZilberPink.Precision.Locus.MaximalSystem
