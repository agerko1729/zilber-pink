import ZilberPink.ZLExact

/-!
# A single low list defining the exact germ
-/

namespace ZilberPink.Precision.Locus

open Filter Coordinates Separation MvPolynomial
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x : ℕ → Vec n} (M : MaximalSystem L u x)

def MaximalSystem.equations (a : ℕ) : Finset (JetRing n) := M.s.image (M.p a)

theorem MaximalSystem.low_equations (hu : Tendsto u (L : Filter ℕ) atTop) :
    LowHeightList L u M.equations := by
  intro f hf
  let g (i : Option (Fin n)) (a : ℕ) := i.elim 0 (M.p a)
  have hh (i) : LowHeight L u (g i) := by
    cases i with
    | none => exact lowHeight_zero hu
    | some i => exact M.system.low i
  have he : ∀ᶠ a in (L : Filter ℕ), ∃ i, g i a = f a := by
    refine .of_forall fun a => ?_
    rcases hf a with h | h
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
      exact ⟨some i,hi⟩
    exact ⟨none,h.symm⟩
  obtain ⟨i,hi⟩ := Ultrafilter.eventually_exists_iff.mp he
  exact lowHeight_congr (hh i) hi

theorem MaximalSystem.equations_iff (a : ℕ) (y : Vec n) :
    (∀ p ∈ M.equations a, eval y p = 0) ↔ (∀ i ∈ M.s, eval y (M.p a i) = 0) := by
  simp only [equations,Finset.forall_mem_image]

theorem MaximalSystem.zero_equations :
    ∀ᶠ a in (L : Filter ℕ), ∀ p ∈ M.equations a, eval (x a) p = 0 :=
  M.system.zero.mono fun a h => (M.equations_iff a _).mpr h

theorem MaximalSystem.lands :
    ∀ᶠ a in (L : Filter ℕ), ∀ᶠ t in 𝓝 0, ∀ p ∈ M.equations a, eval ((M.chart a).c t) p = 0 := by
  filter_upwards [M.system.zero] with a hz
  filter_upwards [(M.chart a).equation] with t ht
  apply (M.equations_iff a _).mpr
  intro i hi
  have hv := (range_directions M.s _).mp ⟨t,rfl⟩ i hi
  simpa only [values,Pi.add_apply,hz i hi,hv,add_zero] using congrFun ht i

end
end ZilberPink.Precision.Locus
