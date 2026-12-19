import ZilberPink.AOMatrixOrbit

/-!
# From a line through a curve group to the base group

The two comparison maps, surjectivity onto the base
group, equivariance on traces, and the restricted
representation are supplied. Only the trace orbit
on the line is assumed finite.
-/

namespace ZilberPink.Arithmetic

open Set

variable {K B L C X : Type*} [Field K] [CharZero K] [Group L] [Group C] [Group X] {r s : ℕ}

theorem finite_traceOrbit_of_curve (α : B → MulAut L) (β : B → MulAut C) (γ : B → MulAut X)
    (i : C →* L) (q : C →* X) (hq : Function.Surjective q)
    (ρ : L →* Square K r) (σ : X →* Square K s)
    (hl : ∀ b c, (ρ (i (β b c))).trace = (ρ (α b (i c))).trace)
    (hx : ∀ b c, (σ (q (β b c))).trace = (σ (γ b (q c))).trace)
    (hr : TraceSeparates (ρ.comp i)) (f : (Fin s → K) →ₗ[K] (Fin r → K))
    (hi : Function.Injective f) (he : ∀ c w, f ((σ (q c)).mulVec w) = (ρ (i c)).mulVec (f w))
    (h : (traceOrbit α (matrixTrace ρ)).Finite) : (traceOrbit γ (matrixTrace σ)).Finite := by
  have hc : (traceOrbit β (matrixTrace (ρ.comp i))).Finite := by
    refine (h.image fun χ => χ ∘ i).subset ?_
    rintro _ ⟨b, rfl⟩
    exact ⟨_, mem_range_self b, funext fun c => (hl b c).symm⟩
  have hu := finite_traceOrbit_submatrix β (ρ.comp i) (σ.comp q) hr f hi he hc
  have hh : Function.Injective (fun χ : X → K => χ ∘ q) := by
    intro a b h
    funext x
    obtain ⟨c, rfl⟩ := hq x
    exact congrFun h c
  refine Finite.of_injOn ?_ hh.injOn hu
  rintro _ ⟨b, rfl⟩
  exact ⟨b, funext (hx b)⟩

end ZilberPink.Arithmetic
