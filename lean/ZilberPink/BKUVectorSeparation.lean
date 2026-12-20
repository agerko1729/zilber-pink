import ZilberPink.BKUVectorLie

/-!
# Displacement at a precision independent of the Hodge structure

The dyadic operator belongs to the integral local stabilizer
of the competing vector. The bound is linear in the bit
lengths of both vectors. The second coefficient depends on
the format and can be large.
-/

namespace ZilberPink.Coordinates.Tensor.BKUDetector

noncomputable section

theorem coarse_separation (r m k : ℕ) :
    ∃ C : ℕ, ∀ (w : ℤ) (a : Fin r → ℤ) {B : Mat r}, B.det ≠ 0 →
      ∀ (h h' : ℕ) (u v : Word r m k → ℤ), (∀ i, |u i| ≤ (2:ℤ)^h) →
        (∀ i, |v i| ≤ (2:ℤ)^h') → ¬ Fixes (pointGroup w a B) u → Fixes (pointGroup w a B) v →
        ∃ T ∈ operators (rational_stabilizer v),
          (tensorOver m k T).mulVec (integralLift v ℤ_[2]) = integralLift v ℤ_[2] ∧
          ¬ FixedMod T (h+C*(1+h')) u := by
  obtain ⟨D,hD⟩ := bounded_stabilizer r m k
  obtain ⟨C,hC⟩ := lie_of_fixedMod r m k
  refine ⟨D+C,?_⟩
  intro w a B hB h h' u v hu hv hn hf
  have hh : ¬ ∀ T ∈ operators (rational_stabilizer v), FixedMod T (h+(D+C)*(1+h')) u := by
    intro he
    have hd : h + (1+h')*D + C ≤ h + (D+C)*(1+h') := by nlinarith only [Nat.zero_le (C*h')]
    have ht := hC (rational_stabilizer v) h _ (hD _ v hv) u hu (fun T hT => (he T hT).mono hd)
    have hr := rational_pointGroup w a B hB
    have hs : pointGroup w a B ⊆ stabilizer v := fun _ hT => ⟨hr.det_ne hT,hf _ hT⟩
    have hi := (lieSpace_mono hr (rational_stabilizer v) hs).trans ht
    have ha : pointGroup w a B ⊆ stabilizer u :=
      (rational_stabilizer u).pointGroup_subset_of_lie hB hi
    exact hn (fun _ hT => (ha hT).2)
  push Not at hh
  obtain ⟨T,hT,hm⟩ := hh
  exact ⟨T,hT,operators_stabilize v hT,hm⟩

end
end ZilberPink.Coordinates.Tensor.BKUDetector
