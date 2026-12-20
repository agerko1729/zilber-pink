import ZilberPink.ModularValuationArray
import ZilberPink.ModularValuationPattern

/-! Two families of rational primes realize the required places. -/

namespace ZilberPink.Legendre.ModularValuation

open CM Set Function Filter
open scoped Topology
noncomputable section

namespace ArrayData
variable {I : Type} (E : ArrayData I)

def pole (k : I) : ℂ := E.a k
def shift (k : I) : ℂ := (E.d k : ℂ)⁻¹

theorem pole_ne_zero (k : I) : E.pole k ≠ 0 := Nat.cast_ne_zero.mpr (E.ha k).ne'

theorem pattern : Pattern E.pole E.shift := by
  have e (k : I) (V : ValuationSubring ℂ) : E.shift k ∉ V ↔ (E.d k : ℂ) ∈ V.nonunits :=
    inv_notMem_iff V (Nat.cast_ne_zero.mpr (E.hd k).ne')
  constructor
  · intro i j
    obtain ⟨p,hp,hb,hc⟩ := E.pairs i j
    obtain ⟨V,hV⟩ := exists_over_prime hp
    have h (n : ℕ) (hn : 0 < n) (hl : n < p) : (n : ℂ) ∉ V.nonunits :=
      fun ht => hl.not_ge (Nat.le_of_dvd hn ((hV n).mp ht))
    refine ⟨V,fun k => (e k V).trans ((hV _).trans (hc k)),?_,fun k => ?_⟩
    · have f (k l : I) (he : E.a l < E.a k) : E.pole k - E.pole l ∉ V.nonunits := by
        unfold pole
        rw [←Nat.cast_sub he.le]
        exact h _ (Nat.sub_pos_of_lt he) ((Nat.sub_le _ _).trans_lt (hb k))
      intro k l hkl ht
      rcases lt_or_gt_of_ne (E.inj.ne hkl) with he|he
      · exact f l k he (by rw [←neg_sub];exact V.nonunits.neg_mem ht)
      exact f k l he ht
    exact not_not.mp (mt (inv_notMem_iff V (E.pole_ne_zero k)).mp (h _ (E.ha k) (hb k)))
  intro i j _
  obtain ⟨p,hp,hb,hc⟩ := E.triples i j
  obtain ⟨V,hV⟩ := exists_over_prime hp
  have hu (k) : E.pole k ∈ V.nonunits ↔ k = i ∨ k = j := (hV _).trans (hb k)
  have hj := (hu j).mpr (Or.inr rfl)
  refine ⟨V,fun k => (e k V).trans ((hV _).trans (hc k)),V.nonunits.sub_mem ((hu i).mpr (Or.inl rfl)) hj,?_⟩
  intro k hi hk ht
  apply not_or.mpr ⟨hi,hk⟩
  exact (hu k).mp (by simpa using V.nonunits.sub_mem hj ht)

end ArrayData

end
end ZilberPink.Legendre.ModularValuation
