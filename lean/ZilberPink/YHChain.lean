import ZilberPink.YHDensity
import ZilberPink.YHWords

/-!
# Energy along a chain of disks in a flat marking

The last disk can be a lift of the initial one reached
after continuation along a based loop.
-/

namespace ZilberPink.Energy.Hermitian

open Matrix

variable {r : ℕ}

def Chart.Next (P Q : Chart r) : Prop :=
  P.disk.Next Q.disk ∧ Set.EqOn P.H Q.H (P.disk.lens Q.disk).region

theorem Chart.Next.mean_le {P Q : Chart r} (h : P.Next Q) {v : Vec r} (hv : v ≠ 0) :
    |P.mean v - Q.mean v| ≤ 128 * (Real.sqrt P.energy + Real.sqrt Q.energy) := by
  have he : Set.EqOn (fun z => logNorm (P.H z) v) (fun z => logNorm (Q.H z) v)
      (P.disk.lens Q.disk).region := fun _ hx => congrArg (fun H => logNorm H v) (h.2 hx)
  refine (h.1.mean_le_of_variation he (P.integrable hv) (Q.integrable hv)
    (P.dispersion hv) (Q.dispersion hv)).trans_eq ?_
  ring

structure Chain (P : Chart r) (A : Mat r) (E : ℝ) (n : ℕ) where
  chart : ℕ → Chart r
  start : P.Closes (chart 0) 1
  next : ∀ i < n, (chart i).Next (chart (i + 1))
  energy : ∀ i ≤ n, (chart i).energy ≤ E
  closes : P.Closes (chart n) A

namespace Chain

variable {P : Chart r} {A : Mat r} {E : ℝ} {n : ℕ} (c : Chain P A E n)

include c

theorem variation {v : Vec r} (hv : v ≠ 0) :
    |P.mean v - P.mean (A.mulVec v)| ≤ 256 * n * Real.sqrt E := by
  have ht (i : ℕ) (hi : i ≤ n) : |P.mean v - (c.chart i).mean v| ≤ 256 * i * Real.sqrt E := by
    induction i with
    | zero => rw [c.start.mean_eq, one_mulVec]; simp
    | succ i ih =>
      have h := (c.next i (by omega)).mean_le hv
      have hx := Real.sqrt_le_sqrt (c.energy i (by omega))
      have hy := Real.sqrt_le_sqrt (c.energy (i + 1) hi)
      have hh := abs_sub_le (P.mean v) ((c.chart i).mean v) ((c.chart (i + 1)).mean v)
      rw [Nat.cast_succ]
      linarith only [hh, hx, hy, h, ih (by omega)]
  rw [← c.closes.mean_eq]
  exact ht n le_rfl

theorem growth : Growth P.mean A (256 * n * Real.sqrt E) := by
  intro v hv
  have hn : v ≠ 0 := fun h => hv (by rw [h, mulVec_zero])
  linarith only [(abs_le.mp (c.variation hn)).1]

theorem growth_inverse {B : Mat r} (he : A * B = 1) : Growth P.mean B (256 * n * Real.sqrt E) := by
  intro v hv
  have h := (abs_le.mp (c.variation hv)).2
  rw [mulVec_mulVec, he, one_mulVec] at h
  linarith only [h]

end Chain
end ZilberPink.Energy.Hermitian
