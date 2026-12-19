import ZilberPink.CharacterPatch
import ZilberPink.CharacterChangeCoherence

/-!
# Local compatibility of the fundamental group identifications
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Cut Hermitian

variable {B : Type*} [TopologicalSpace B] {q : ℕ} (D : Family B q)

variable {D} {x y : B} (C : Chart D x) (E : Chart D y) (hy : y ∈ C.patch)

theorem Chart.isSmall (y : B) (h : y ∈ C.patch) : (C.e y h).Small :=
  ⟨(C.smooth y h).differentiable one_ne_zero,C.small y h⟩

include hy in
theorem Chart.agree_sites : ∀ᶠ z in 𝓝 y, ∀ (h : z ∈ C.patch) (k : z ∈ E.patch),
    EqOn ((C.e y hy).trans (E.e z k)).map (C.e z h).map ((D.X x).P : Set ℂ) := by
  have ht (i j) : ∀ᶠ z in 𝓝 y,
      D.branch x z i = D.branch y z j → D.branch x y i = D.sites y j := by
    by_cases he : D.branch x y i = D.sites y j
    · exact .of_forall fun _ _ => he
    have h₁ := continuousAt_pi.mp (C.continuous y hy) i
    have h₂ := continuousAt_pi.mp (E.continuous y E.mem) j
    have hh := (h₁.sub h₂).eventually_ne (show D.branch x y i-D.branch y y j ≠ 0 by
      rw [D.center]
      exact sub_ne_zero.mpr he)
    exact hh.mono fun _ h h' => (h (sub_eq_zero.mpr h')).elim
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (ht i))] with z hxy h k w hw
  rw [← D.cover] at hw
  obtain ⟨i,rfl⟩ := hw
  have hi : D.branch x z i ∈ range (D.branch y z) := by
    rw [E.cover z k,← C.cover z h]
    exact mem_range_self i
  obtain ⟨j,hj⟩ := hi
  change (E.e z k).map ((C.e y hy).map (D.sites x i)) = (C.e z h).map (D.sites x i)
  rw [C.values,hxy i j hj.symm,E.values,C.values,hj]

include hy in
theorem Chart.agree_loops : ∀ᶠ z in 𝓝 y, ∀ (h : z ∈ C.patch) (k : z ∈ E.patch),
    (C.e z h).loops = (C.e y hy).loops.trans (E.e z k).loops :=
  (C.agree_sites E hy).mono fun z he h k =>
    Change.loops_coherent (C.isSmall y hy) (E.isSmall z k) (C.isSmall z h) (he h k)

end
end ZilberPink.Energy.Characters
