import ZilberPink.CMCloseOrbit
import ZilberPink.LegendreShiftBound

/-!
# Finiteness for two Legendre parameters differing by one
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

/-- The two shared cusps preclude a direct application of a
criterion requiring only finite CM values at the boundary. -/
theorem finite_shifted :
    {z : ℂ × ℂ | z.1 ∈ exceptional ∧ z.2 ∈ exceptional ∧ z.2 = z.1-1}.Finite := by
  let S := {z : ℂ × ℂ | z.1 ∈ exceptional ∧ z.2 ∈ exceptional ∧
    z.2 = z.1-1 ∧ jInvariant z.1 ≠ jInvariant z.2}
  obtain ⟨C,hC,hb⟩ := shifted_bound
  have hs : S.Finite := by
    apply finite_of_close_conjugates S (fun _ h => ⟨h.1,h.2.1⟩) C hC.le 4
    rintro z ⟨hx,hy,he,hn⟩ σ m hu hv
    refine ⟨?_,hb _ _ _ (exceptional_stable hx σ) (exceptional_stable hy σ) hu hv ?_⟩
    · rw [← map_jInvariant,← map_jInvariant]
      exact σ.injective.ne hn
    rw [he,map_sub,map_one]
  apply (hs.union finite_shifted_equal).subset
  rintro z ⟨hx,hy,he⟩
  by_cases h : jInvariant z.1 = jInvariant z.2
  · exact Or.inr ⟨hx,hy,he,h⟩
  exact Or.inl ⟨hx,hy,he,h⟩
end
end ZilberPink.Legendre
