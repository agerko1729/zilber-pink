import ZilberPink.LegendreDilation
import ZilberPink.LegendreExceptions

/-!
# Countably many slopes contain a second pair of quadratic periods
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}

namespace Dilation

open AffineLine
variable {c : ℂ}

/-- Include the horizontal line and collisions with a deleted value. -/
def bad : Set ℂ :=
  insert 0 ((fun p : ℂ × ℂ => (p.2 - 1/2)/(p.1 - 1/2)) ''
    (exceptional ×ˢ insert 0 (insert 1 exceptional)))

theorem countable_bad : bad.Countable :=
  (((countable_exceptional.prod ((countable_exceptional.insert 1).insert 0)).image _).insert 0)

theorem exists_good : ∃ c : ℂ, c ∉ bad := by
  by_contra! h
  exact Set.not_countable_univ (α := ℝ)
    ((countable_bad.preimage Complex.ofReal_injective).mono (fun t _ => h (t:ℂ)))

theorem nonzero (h : c ∉ bad) : c ≠ 0 := fun he => h (Or.inl he)

theorem avoids (h : c ∉ bad) {w : ℂ} (hw : w ∈ exceptional) (hne : w ≠ 1/2) :
    1/2 + c*(w-1/2) ∉ insert 0 (insert 1 exceptional) := by
  intro he
  refine h (Or.inr ⟨(w,1/2+c*(w-1/2)),⟨hw,he⟩,?_⟩)
  apply (div_eq_iff (sub_ne_zero.mpr hne)).mpr
  exact add_sub_cancel_left _ _

theorem two_notMem (h : c ∉ bad) : (2:ℂ) ∉ poles c := by
  have ha := avoids h two_exceptional (by norm_num)
  have hc := nonzero h
  simp only [poles,Finset.mem_insert,Finset.mem_singleton]
  rintro (he | he | he | he)
  · norm_num at he
  · norm_num at he
  · apply ha
    left
    refine (congrArg (fun t : ℂ => 1/2 + c*(t-1/2)) he).trans ?_
    unfold lower
    field_simp
    ring
  · apply ha
    right
    left
    refine (congrArg (fun t : ℂ => 1/2 + c*(t-1/2)) he).trans ?_
    unfold upper
    field_simp
    ring

theorem center_rank (h : c ≠ 0) : (system h).pointOrbitRank (center h) = 0 := by
  apply ((left c).variation.directSum_zero_iff (right h).variation rfl _).mpr
  refine ⟨(left c).orbitRank_half (left_f _), (right h).orbitRank_half ?_⟩
  change 1/2+c*(1/2-1/2)=1/2
  ring

theorem rank_zero (h : c ∉ bad) (x : Space (poles c)) :
    (system (nonzero h)).pointOrbitRank x = 0 ↔ x = center (nonzero h) := by
  refine ⟨fun hx => ?_,fun he => he.symm ▸ center_rank (nonzero h)⟩
  obtain ⟨hu,hv⟩ := ((left c).variation.directSum_zero_iff (right (nonzero h)).variation rfl x).mp hx
  rw [Parameter.rank_zero,left_f] at hu
  apply coord_injective
  by_contra he
  exact avoids h hu he (Or.inr (Or.inr (((right (nonzero h)).rank_zero x).mp hv)))

end Dilation
end
end ZilberPink.Legendre
