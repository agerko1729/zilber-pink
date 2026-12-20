import ZilberPink.BKUFieldPairing

/-!
# A multiplicity bound over the arithmetic envelope of the center
-/

namespace ZilberPink.Coordinates.CovariantRow

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix Module
variable {m n r : ℕ}

variable {x : Vec n} {C : Specialization.Chart x m} (E : Equation C r)
    {b u : Vec m → Vec r}

namespace Equation

variable {E}

theorem vanishes_iff_short (hb : Regular C b) (hu : E.Solution u) :
    (∀ᶠ t in 𝓝 0, pair b u t = 0) ↔ ∀ l : List (Fin m), l.length < r → iterate (pair b u) l 0 = 0 := by
  constructor
  · intro h l _
    have hz (l : List (Fin m)) : iterate (fun _ : Vec m => 0) l = fun _ => 0 := by
      induction l with
      | nil => rfl
      | cons i l ih => rw [iterate,ih]; ext t; simp [along]
    exact (iterate_congr h l).self_of_nhds.trans (congrFun (hz l) 0)
  intro h
  have he (l : List (Fin m)) : iterate (pair b u) l 0 = E.frame.word (b 0) l ⬝ᵥ u 0 := by
    rw [(E.iterate_pair hb hu l).self_of_nhds,pair,E.word_center hb]
  have hS (v : Vec r) (hv : v ∈ E.frame.rows (b 0) r) : v ⬝ᵥ u 0 = 0 := by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨l,hl,rfl⟩ := hv
      rw [←he,h l hl]
    | zero => simp
    | add v w _ _ hv hw => rw [add_dotProduct,hv,hw,add_zero]
    | smul c v _ hv => rw [smul_dotProduct,hv,smul_zero]
  let S := Set.range (iterate (pair b u))
  refine eventually_zero_of_partials (S:=S) ?_ ?_ ⟨[],rfl⟩ (E.analytic_pair hb hu)
  · rintro _ ⟨l,rfl⟩
    rw [he,hS _ (E.frame.mem_short _ l)]
  rintro _ ⟨l,rfl⟩ i
  exact ⟨i::l,rfl⟩

/-- A finite-order failure gives a single regular row whose pairing
vanishes at the center with nonzero first derivative. -/
theorem crossing (hb : Regular C b) (hu : E.Solution u) (hz : pair b u 0 = 0)
    (hn : ¬ ∀ᶠ t in 𝓝 0, pair b u t = 0) :
    ∃ (l : List (Fin m)) (i : Fin m), l.length + 1 < r ∧ pair (E.word b l) u 0 = 0 ∧
      along i (pair (E.word b l) u) 0 ≠ 0 := by
  by_contra h
  push Not at h
  apply hn
  apply (vanishes_iff_short hb hu).mpr
  intro l
  induction l with
  | nil => exact fun _ => hz
  | cons i l ih =>
    intro hl
    have ht : l.length + 1 < r := hl
    have he := E.iterate_pair hb hu l
    exact (along_congr he i).self_of_nhds.trans (h l i ht (he.self_of_nhds.symm.trans (ih (by omega))))

end Equation

end
end ZilberPink.Coordinates.CovariantRow
