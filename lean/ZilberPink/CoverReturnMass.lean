import ZilberPink.CoverReturnBudget
import ZilberPink.PacketCurveEstimates

/-!
# Charging only the degree above a point of the low locus

The coordinates on the low sheet and the extra
coordinates on a cover use separate degree
bounds. Only heights on the low locus enter.
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Filter Metric Coordinates Separation
open scoped Topology
noncomputable section

open LineApprox.LocalPacket.Cluster

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x : ℕ → Vec n} {N : MaximalSystem L u x}
    {a : ℕ} {j : Fin (dimension N.s) ↪ Fin n} {R : ℝ}

variable {q b : ℕ} {E : CoeffField} {z : ℂ} {v : Vec q} {V : ℂ → Set (Vec q)}

def FiberBound (E : CoeffField) (z : ℂ) (y : Vec n) (v : Vec q) (b : ℕ) : Prop :=
  ∃ T : Finset (Vec q), T.card ≤ b ∧
    ∀ σ : ℂ ≃+* ℂ, (∀ a : E, σ (a:ℂ) = a) → σ z = z → σ ∘ y = y → σ ∘ v ∈ T

theorem fiberBound_id (E : CoeffField) (z : ℂ) (v : Vec n) : FiberBound E z v v 1 :=
  ⟨{v},by simp,fun _ _ _ h => Finset.mem_singleton.mpr h⟩

theorem fiberBound_of_finite_fiber (π : Vec q → Vec n) (hi : ∀ σ : ℂ ≃+* ℂ, (∀ a : E, σ (a:ℂ) = a) → σ z = z → σ ∘ v ∈ V z ∧ π (σ ∘ v) = σ ∘ π v)
    (hf : {x ∈ V z | π x = π v}.Finite) (hc : {x ∈ V z | π x = π v}.ncard ≤ b) :
    FiberBound E z (π v) v b := by
  refine ⟨hf.toFinset,by rwa [← Set.ncard_eq_toFinset_card _ hf],fun σ hσ hz hπ => ?_⟩
  obtain ⟨h,h'⟩ := hi σ hσ hz
  exact hf.mem_toFinset.mpr ⟨h,h'.trans hπ⟩

theorem FineSheet.cover_bounds (F : N.FineSheet a j R) {c : ℕ} (hc : N.RelativeLift a j R c)
    {m k : ℕ} {S : Finset ℂ} (hS : ConjugateSet E m k S) (hz : z ∈ S)
    (ht : (fun _ => z) ∈ ball (x a ∘ j) R)
    (hv : FiberBound E z (F.lineLift z) v b)
    (hr : ∀ t ∈ S, ∀ w ∈ V t, Curve.Related E z v t w)
    {H K : ℝ} (hH : 0 ≤ H) (hK : (Module.finrank ℚ E*m*c:ℕ)*H ≤ K) :
    Curve.Bounds E z v S V b H K := by
  obtain ⟨D,hD,hE,hz',hd⟩ := hS.field z hz
  letI := hD
  obtain ⟨J,hJ,hDJ,hx,hd'⟩ := F.line_field hc ht hz'
  letI := hJ
  obtain ⟨T,hb,hv⟩ := hv
  obtain ⟨A,hA,hJA,hy,hd''⟩ := Curve.field_of_orbit (E:=J) (fun σ hσ =>
    hv σ (fun a => hσ ⟨a.val,hDJ (hE a.property)⟩) (hσ ⟨z,hDJ hz'⟩) (funext fun i => hσ ⟨_,hx i⟩))
  letI := hA
  have he := hd''.trans (Nat.mul_le_mul (hd'.trans (Nat.mul_le_mul_right c hd)) hb)
  refine Curve.bounds_of_degree hS (hE.trans (hDJ.trans hJA)) (hJA (hDJ hz')) hy hr hH ?_
  push_cast at hK
  calc
    _ ≤ ((Module.finrank ℚ E:ℝ)*m*k*c*b)*H := mul_le_mul_of_nonneg_right (by exact_mod_cast he) hH
    _ = (k:ℝ)*b*((Module.finrank ℚ E:ℝ)*m*c*H) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hK (by positivity)

end
end ZilberPink.Precision.Locus.MaximalSystem
