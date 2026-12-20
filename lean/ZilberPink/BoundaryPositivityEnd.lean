import ZilberPink.BoundaryPositivityRestore
import ZilberPink.MovingTestLimit

/-! The central horizontal variation supplies the limiting polarized flag.
Only the central variation needs to be horizontal for the positivity test. -/

namespace ZilberPink.Coordinates.BoundaryPositivity

open Matrix Filter WeightEstimate HodgeMinors NormedSpace
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {a : Fin r → ℤ} {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {N L H : Mat r}
  {E : ℂ → Mat r} {α : Type*} {l : Filter α} {z : α → ℂ} {B F : α → Mat r}

def RanksLE (D : Chains N) (a : Fin r → ℤ) (L B : Mat r) : Prop :=
  ∀ i k, k ∈ D.weights → D.stepDim a L (a i) k ≤ D.stepDim a B (a i) k

theorem ranksLE_eq (D : Chains N) (hd : L.det ≠ 0) : ∀ᶠ B in 𝓝 L,
    RanksLE D a L B ↔ ∀ i k, k ∈ D.weights → D.stepDim a L (a i) k = D.stepDim a B (a i) k := by
  have ht := eventually_all.mpr fun i : Fin r => (eventually_all_finset D.weights).mpr
    (fun k _ => D.stepDim_upper a hd (a i) k)
  filter_upwards [ht] with B hb
  exact ⟨fun h i k hk => le_antisymm (h i k hk) (hb i k hk),fun h i k hk => (h i k hk).le⟩

theorem polarized_limit (D : Chains N) (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N)
    (h : Shift w a Q E (exp N)) (hn : IsNilpotent N)
    (hH : Polarized w a (D.gradedForm hr Q) H) (hf : D.LimitFlag a L H)
    (hL : L.det ≠ 0) (hb : Tendsto B l (𝓝 L)) (hy : Tendsto (fun x => (z x).im) l atTop)
    (he : Rapid l (fun x => Real.sqrt (z x).im) (fun x => F x - B x))
    (hd : ∀ᶠ x in l, RanksLE D a L (B x)) :
    ∀ᶠ x in l, Isotropic w a Q (phase N (z x) * F x) → phase N (z x) * F x ∈ polarizedFrames w a Q := by
  obtain ⟨G,hG,hg⟩ := flag_limit D (Real.tendsto_sqrt_atTop.comp hy) hL hH.basis hb he hf
    (fun i k hk => hd.mono fun x hx => hx i k hk)
  have hc := (h.horizontal Complex.I (by simp)).1
  refine transport_eventually hH hc.nondegenerate hc.parity hG (restore_limit D hr h hn hy) ?_
  filter_upwards [hg,hy.eventually (eventually_gt_atTop 0)] with x hx hy
  refine ⟨by rw [det_mul];exact mul_ne_zero (phase_det N _) hx.1,
    restore_det D hy,restore_real D hr _,fun p => ?_⟩
  rw [←restore_eq D hy (F x)]
  exact mul_steps _ hx.2.2 p

theorem pencil_limitFlag (P : LogPencil w a Q) (D : Chains P.N)
    (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix P.N = P.N) (hL : ∀ p, step a L p = step a (P.A 0) p) :
    ∃ H, Polarized w a (D.gradedForm hr Q) H ∧ D.LimitFlag a L H := by
  obtain ⟨H,hH,hf⟩ := D.exists_limitFlag hr P.shift P.nilp P.analytic P.det
    ((axis_zero.eventually P.branches).mono fun n h => h (vertical n) rfl)
  refine ⟨H,hH,fun k p v hv => hf.leading k p v ((hL p).subset hv),fun p u hu k => ?_⟩
  rw [hL p]
  exact hf.lift p u hu k

theorem pencil_eventually (P : LogPencil w a Q) (D : Chains P.N)
    (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix P.N = P.N) (hL : L.det ≠ 0)
    (hf : ∀ p, step a L p = step a (P.A 0) p)
    (hb : Tendsto B l (𝓝 L)) (hy : Tendsto (fun x => (z x).im) l atTop)
    (he : Rapid l (fun x => Real.sqrt (z x).im) (fun x => F x - B x))
    (hd : ∀ᶠ x in l, RanksLE D a L (B x)) :
    ∀ᶠ x in l, Isotropic w a Q (F x) → phase P.N (z x) * F x ∈ polarizedFrames w a Q := by
  obtain ⟨H,hH,hf'⟩ := pencil_limitFlag P D hr hf
  filter_upwards [polarized_limit D hr P.shift P.nilp hH hf' hL hb hy he hd] with x hx hi
  exact hx (isotropic_phase P.shift P.nilp (z x) hi)

end
end ZilberPink.Coordinates.BoundaryPositivity
