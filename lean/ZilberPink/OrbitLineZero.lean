import ZilberPink.OrbitPacketsLabels
import ZilberPink.OrbitPacketsBall

/-!
# Strict return inequalities for a zero-dimensional sheet
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Coordinates Filter Metric Separation DiskMoments DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q a : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}
open SheetReturns LineApprox.LocalPacket.Cluster
variable {N : MaximalSystem L u x} {j : Fin (dimension N.s) ↪ Fin n} {R : ℝ}
    {π : Fin n → Fin q} {b c : ℕ} {E : CoeffField} {P : PrimeChart.Spec q} {C : CoordinateCover π b}

theorem FineSheet.saving_of_zero [NumberField E] (F : N.FineSheet a j R) (hd : dimension N.s = 0)
    (hb : Set.MapsTo F.lift (ball (x a ∘ j) R) C.base) (h : C.OverField E P) (hE : Gaussian.field ≤ E)
    (hs : F.CoverControl C.base c) {d : ℕ} (hl : N.RelativeLift a j R d)
    {U : Set (Vec (dimension N.s))} (hu : U.Nonempty) {A K : ℝ} (hA : 0 ≤ A)
    (hk : (Module.finrank ℚ E:ℝ) * c * (d + A) ≤ K) (i₀ : F.labels C hb) :
    F.DiskSaving E (F.sheets C hb) π U b A K i₀ := by
  have : IsEmpty (Fin (dimension N.s)) := by rw [hd]; infer_instance
  have hball (z : Vec (dimension N.s)) : z ∈ ball (x a ∘ j) R :=
    (Subsingleton.elim (x a ∘ j) z) ▸ mem_ball_self F.pos
  have hU (z : Vec (dimension N.s)) : z ∈ U := (Subsingleton.elim hu.choose z) ▸ hu.choose_spec
  let T := F.liftedHits π (F.sheets C hb)
  have hT (i : F.labels C hb) (z) : ∃ v ∈ Affine.Zeros E P ∩ T i, v ∘ π ∘ j = z :=
    F.label_lifts hb h i (hball z)
  obtain ⟨B,hB,_,_,hm⟩ := BoxHilbert.ball_returns_zeros P (π ∘ j) (p:=1) (m:=0) (R:=3) (y:=0)
    hE one_ne_zero (by norm_num) (fun i => isEmptyElim i) (b*c) (fun z _ => hs.count h (hball z))
    (T i₀) (fun z _ => hT i₀ z)
  apply F.diskSaving_of_saving hE (fun z _ => hball z) hl le_rfl
  refine ⟨B,0,hB.2,hU _,fun _ _ _ i => isEmptyElim i,?_⟩
  intro L hL h' i
  letI := hL
  let μ := B.mass h' {v ∈ T i | v ∘ π ∘ j ∈ U}
  have hi : 1 ≤ μ * (Module.finrank ℚ E * (b*c) : ℕ) :=
    (hm L h' (T i) (fun z _ => hT i z)).trans (mul_le_mul_of_nonneg_right
      (BoxHilbert.mass_mono B h' (fun _ hv => ⟨hv.1,hU _⟩)) (Nat.cast_nonneg _))
  have hp : 0 < μ := pos_of_mul_pos_left (zero_lt_one.trans_le hi) (Nat.cast_nonneg _)
  refine ⟨hp,?_⟩
  simp only [Nat.cast_zero,add_zero,mul_one]
  calc
    (d:ℝ)+A ≤ μ * (Module.finrank ℚ E * (b*c) : ℕ) * ((d:ℝ)+A) := le_mul_of_one_le_left (by positivity) hi
    _ = b * ((Module.finrank ℚ E:ℝ) * c * (d+A)) * μ := by push_cast; ring
    _ ≤ b * K * μ := by gcongr

end
end ZilberPink.Precision.Locus.MaximalSystem
