import ZilberPink.LineApproxLift
import ZilberPink.PacketCurveDegree

/-!
# Degree and height of lifts of projected conjugates
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Filter Metric Coordinates Separation
open scoped Topology
noncomputable section

open LineApprox.LocalPacket.Cluster

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x : ℕ → Vec n} {N : MaximalSystem L u x}
    {a : ℕ} {j : Fin (dimension N.s) ↪ Fin n} {R : ℝ}

namespace FineSheet

def lineLift (F : N.FineSheet a j R) (t : ℂ) : Vec n := F.lift (fun _ => t)

theorem line_mem (hd : dimension N.s = 1) (i : Fin (dimension N.s)) {z : ℂ} (hz : ‖z-x a (j i)‖ < R) :
    (fun _ => z) ∈ ball (x a ∘ j) R := by
  rw [mem_ball,dist_eq_norm]
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_) hz
  intro k
  have : k = i := Fin.ext (by have := k.isLt; have := i.isLt; omega)
  rw [this]
  exact le_rfl

theorem line_field (F : N.FineSheet a j R) {c : ℕ} (hc : N.RelativeLift a j R c)
    {z : ℂ} (hz : (fun _ => z) ∈ ball (x a ∘ j) R) {E : CoeffField} [NumberField E] (he : z ∈ E) :
    ∃ (J : CoeffField) (_ : NumberField J), E ≤ J ∧ (∀ i, F.lineLift z i ∈ J) ∧
      Module.finrank ℚ J ≤ Module.finrank ℚ E * c := by
  have ht := F.projects _ hz
  have hm (i) : F.lineLift z (j i) ∈ E := by
    rw [show F.lineLift z (j i) = z from congrFun ht i]
    exact he
  obtain ⟨J,hJ,hE,hp,hd,_⟩ := hc E (F.lineLift z) (F.mem_locus hz) (ht.symm ▸ hz) hm
  exact ⟨J,hJ,hE,hp,hd⟩

theorem line_cost (F : N.FineSheet a j R) {c : ℕ} (hc : N.RelativeLift a j R c)
    {z : ℂ} (hz : (fun _ => z) ∈ ball (x a ∘ j) R) {d h : ℕ}
    (he : ArithmeticCost (fun _ : Fin 1 => z) d h) : ArithmeticCost (F.lineLift z) (d*c) (c*(1+h)) := by
  apply F.lift_arithmeticCost hc hz
  obtain ⟨E,hE,hg,he,hd,hb⟩ := he
  exact ⟨E,hE,hg,fun _ => he 0,hd,fun J hJ hi v hv i =>
    hb J hi (fun _ => v i) (funext fun _ => congrFun hv i) 0⟩

end FineSheet

theorem lift_cost_saving {k u δ : ℝ} {c d b : ℕ} (hk : 0 < k) (hu : 1 ≤ u) (he : 0 < δ)
    (hc : (1+(c:ℝ))^2 ≤ k^(δ/2)) (hb : (d:ℝ)*(b+u^δ) ≤ k^(1-δ)) :
    ((d*c:ℕ):ℝ)*((c*(1+b):ℕ)+u^(δ/2)) ≤ k^(1-δ/2) := by
  have hB : (c*(1+b):ℕ)+u^(δ/2) ≤ (1+(c:ℝ))*((b:ℝ)+u^δ) := by
    push_cast
    linarith [Real.rpow_le_rpow_of_exponent_le hu (show δ/2 ≤ δ by linarith),
      mul_le_mul_of_nonneg_left (Real.one_le_rpow hu he.le) (Nat.cast_nonneg (α:=ℝ) c),Nat.cast_nonneg (α:=ℝ) b]
  calc
    _ ≤ ((d:ℝ)*(1+c))*((1+(c:ℝ))*(b+u^δ)) := by
      refine mul_le_mul ?_ hB (by positivity) (by positivity)
      push_cast
      linarith
    _ = (1+(c:ℝ))^2*((d:ℝ)*(b+u^δ)) := by ring
    _ ≤ k^(δ/2)*k^(1-δ) := mul_le_mul hc hb (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hk]; congr 1; ring

end
end ZilberPink.Precision.Locus.MaximalSystem
