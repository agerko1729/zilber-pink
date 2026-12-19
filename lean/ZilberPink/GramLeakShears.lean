import ZilberPink.GramLeakShift
import ZilberPink.CauchyGateMatrix

namespace ZilberPink.GramLeak

open Set Function Filter
open scoped Topology
noncomputable section

open Matrix CauchyGate
variable {I : Type} [Fintype I] [DecidableEq I]

theorem logVol_upper (A : Matrix I I ℂ) : logVol (upper A) ≤ slack (I ⊕ I) + logVol A := by
  let N : Matrix (I ⊕ I) (I ⊕ I) ℂ := fromBlocks 0 A 0 0
  have he : upper A = 1 + N := by
    unfold upper N
    rw [← fromBlocks_one,fromBlocks_add]
    simp
  have hn : mass N = mass A := by
    unfold mass N
    rw [fromBlocks_conjTranspose,fromBlocks_multiply,← fromBlocks_one,fromBlocks_add]
    simp
  rw [he]
  simpa only [logVol,hn] using logVol_shift N

theorem logVol_lower (A : Matrix I I ℂ) : logVol (lower A) ≤ slack (I ⊕ I) + logVol A := by
  let N : Matrix (I ⊕ I) (I ⊕ I) ℂ := fromBlocks 0 0 A 0
  have he : lower A = 1 + N := by
    unfold lower N
    rw [← fromBlocks_one,fromBlocks_add]
    simp
  have hn : mass N = mass A := by
    unfold mass N
    rw [fromBlocks_conjTranspose,fromBlocks_multiply,← fromBlocks_one,fromBlocks_add]
    simp
  rw [he]
  simpa only [logVol,hn] using logVol_shift N

theorem logVol_unitary {T : Matrix I I ℂ} (h : T*Tᴴ = 1) : logVol T ≤ slack I := by
  simpa only [logVol,mass,h,conjTranspose_one,mul_one] using logVol_one (I := I)

/-- A finite-dimensional, unscaled estimate. The dimensional term
vanishes per output coordinate after multiplying by a scale tending to zero. -/
theorem logVol_gate (A B : Matrix I I ℂ) :
    logVol (gate A B) ≤ 4*slack (I ⊕ I) + 2*logVol A + logVol B := by
  let T : Matrix (I ⊕ I) (I ⊕ I) ℂ := fromBlocks 0 (-1) 1 0
  have ht : T*Tᴴ = 1 := by simp [T,fromBlocks_conjTranspose,fromBlocks_multiply]
  have h₁ := logVol_mul (upper A) (lower (-B))
  have h₂ := logVol_mul (upper A * lower (-B)) (upper A)
  have h₃ := logVol_mul (upper A * lower (-B) * upper A) T
  have hb := logVol_lower (-B)
  rw [logVol_neg] at hb
  rw [factor]
  change logVol (_ * T) ≤ _
  linarith only [logVol_upper A,hb,logVol_unitary ht,h₁,h₂,h₃]

end
end ZilberPink.GramLeak
