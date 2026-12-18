import ZilberPink.FrameClosure
import ZilberPink.FlagOrbitDerivative

/-!
# Tensor filtration conditions on a Zariski closure of frames

Every tensor coefficient in the inverse frame is regular on GL.
Negative-weight vanishing therefore passes to a Zariski closure.
At a polarized point, reality then gives vanishing in both signs.
-/

namespace ZilberPink.Coordinates.Tensor

variable {r m k : ℕ} {a : Fin r → ℤ} {w b : ℤ} {S : Set (Mat r)} {B : Mat r}

private theorem rho_inv_regular (s t : Word r m k) :
    FrameRegular (fun A : Mat r => rho m k A⁻¹ s t) := by
  have hp (i j : Option (Fin r)) : FrameRegular (fun A : Mat r => pad A⁻¹ i j) := by
    cases i <;> cases j
    · exact FrameRegular.const _
    · exact FrameRegular.const _
    · exact FrameRegular.const _
    · exact FrameRegular.inv_entry _ _
  unfold rho Plucker.power
  apply FrameRegular.prod Finset.univ
  intro i
  unfold Stack.block
  split
  · exact FrameRegular.prod Finset.univ fun j => hp _ _
  · exact FrameRegular.const _

theorem rho_inv_mulVec_regular (v : Word r m k → ℂ) (s : Word r m k) :
    FrameRegular (fun A : Mat r => (rho m k A⁻¹).mulVec v s) := by
  change FrameRegular (fun A : Mat r => ∑ t, rho m k A⁻¹ s t * v t)
  exact FrameRegular.sum Finset.univ fun t => (rho_inv_regular s t).mul (FrameRegular.const _)

theorem vanishing_below_on_closure {v : Word r m k → ℂ}
    (hS : ∀ A ∈ S, A.det ≠ 0)
    (hv : ∀ A ∈ S, ∀ s, weight w a s < b → (rho m k A⁻¹).mulVec v s = 0)
    (hB : B ∈ frameClosure S) :
    ∀ s, weight w a s < b → (rho m k B⁻¹).mulVec v s = 0 :=
  fun s hs => (rho_inv_mulVec_regular v s).zero_of_mem_closure hS (fun A h => hv A h s hs) hB

end ZilberPink.Coordinates.Tensor
