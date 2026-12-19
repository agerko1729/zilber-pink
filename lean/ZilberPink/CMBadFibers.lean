import ZilberPink.CMAtInfinity

/-!
# Finite fibers where a leading coefficient vanishes
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace AtInfinity

open Polynomial

theorem finite_preimage {S : Set ℂ} (hf : S.Finite) :
    {x ∈ exceptional | jInvariant x ∈ S}.Finite := by
  apply (hf.biUnion fun y _ => finite_jInvariant_fiber y).subset
  exact fun _ h => mem_iUnion₂.mpr ⟨_,h.2,h.1.1,h.1.2.1,rfl⟩

def NoLines (P : Bivar) : Prop := ∀ t, P.leadingCoeff.eval t = 0 → ∃ s, value P s t ≠ 0

def degenerate (P : Bivar) : Set (ℂ × ℂ) :=
  {z | z.1 ∈ exceptional ∧ z.2 ∈ exceptional ∧
    value P (jInvariant z.1) (jInvariant z.2) = 0 ∧ P.leadingCoeff.eval (jInvariant z.2) = 0}

theorem finite_degenerate {P : Bivar} (hp : P ≠ 0) (hl : NoLines P) : (degenerate P).Finite := by
  let T := {y ∈ exceptional | P.leadingCoeff.IsRoot (jInvariant y)}
  have hT : T.Finite := finite_preimage (finite_setOf_isRoot (leadingCoeff_ne_zero.mpr hp))
  let r := fun y => P.map (evalRingHom (jInvariant y))
  have he (x y : ℂ) : (r y).eval x = value P x (jInvariant y) := eval_map _ _
  have hn (y) (hy : y ∈ T) : r y ≠ 0 := by
    obtain ⟨t,ht⟩ := hl _ hy.2
    intro hz
    exact ht (by rw [← he,hz,eval_zero])
  let S := fun y => {x ∈ exceptional | (r y).IsRoot (jInvariant x)}
  have hs (y) (hy : y ∈ T) : (S y).Finite := finite_preimage (finite_setOf_isRoot (hn y hy))
  apply (hT.biUnion fun y hy => (hs y hy).prod (finite_singleton y)).subset
  rintro ⟨x,y⟩ ⟨hx,hy,hv,hr⟩
  exact mem_iUnion₂.mpr ⟨y,⟨hy,hr⟩,⟨hx,(he _ _).trans hv⟩,rfl⟩

end AtInfinity
end
end ZilberPink.Legendre
