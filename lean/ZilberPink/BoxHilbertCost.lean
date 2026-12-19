import ZilberPink.BoxHilbertSheets

/-!
# Height cost over the selected sheet
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Coordinates Filter Metric Separation DiskMoments DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q a : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}
variable {N : MaximalSystem L u x} {j : Fin (dimension N.s) ↪ Fin n} {R : ℝ}
    {E : CoeffField} [NumberField E] {P : PrimeChart.Spec q} {π : Fin n → Fin q}
    {b c d m : ℕ} {ι : Type}

namespace FineSheet

variable {F : N.FineSheet a j R} {T : ι → Set (Vec q)} {p : BoxHilbert.Poly E (dimension N.s)}

theorem Sheets.cost (hE : Gaussian.field ≤ E) (hp : p ≠ 0) (hR : 2/(2:ℝ)^m < R)
    (hy : ∀ i, ‖x a (j i)‖ + 1 ≤ (2:ℝ)^m) (hs : N.FiberSupport a j R E c)
    (hl : N.RelativeLift a j R d)
    (h : F.Sheets E P π (ball (x a ∘ j) R ∩ BoxHilbert.avoids p) T b)
    {w t : ℝ} (hw : 0 ≤ w)
    (ht : ((d:ℝ)*(5*m+14)+w) * (Module.finrank ℚ E:ℝ) * c ≤ t) (i₀ : ι) :
    F.DiskSaving E T π (ball (x a ∘ j) R ∩ BoxHilbert.avoids p) b w t i₀ := by
  obtain ⟨A,hA,hπ,hf,hμ⟩ := h.returns hE hp hR hy hs i₀
  apply F.diskSaving_of_saving hE Set.inter_subset_left hl le_rfl
  refine ⟨A,5*m+13,hA.2,hπ,hf,fun K _ hK i => ?_⟩
  let μ := A.mass hK {v ∈ F.liftedHits π T i | v ∘ π ∘ j ∈ ball (x a ∘ j) R ∩ BoxHilbert.avoids p}
  have hm : 1 ≤ μ*((Module.finrank ℚ E:ℝ)*(b*c)) := by simpa only [Nat.cast_mul] using hμ K hK i
  have hpos : 0 < μ := pos_of_mul_pos_left (zero_lt_one.trans_le hm) (by positivity)
  let Q := (d:ℝ)*(5*m+14)+w
  refine ⟨hpos,?_⟩
  calc
    _ = Q := by simp only [Q,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]; ring
    _ ≤ Q * (μ*((Module.finrank ℚ E:ℝ)*(b*c))) := le_mul_of_one_le_right (by unfold Q; positivity) hm
    _ = (b*μ) * (Q*Module.finrank ℚ E*c) := by ring
    _ ≤ (b*μ)*t := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by ring

end FineSheet
end
end ZilberPink.Precision.Locus.MaximalSystem
