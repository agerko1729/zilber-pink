import ZilberPink.CauchyValue
import ZilberPink.CauchyTestGerm

/-!
# Reading a section in each smooth local solution of the differential system
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

namespace CauchySystem

open Energy MeasureTheory
open scoped ContDiff

variable {ι : Type} [Fintype ι] {C : Coeff plane ι} (T : Current C)
  {x : ℂ} {f g : Test plane ι}

abbrev Fields (ι : Type) := ι → ℂ → ℂ

variable {u : Fields ι}

def Solves (C : Coeff plane ι) (u : Fields ι) (x : ℂ) : Prop :=
  ∀ i, smooth (u i) x ∧ D (u i) x = ∑ j, (C i j).val x * u j x

def Represents (f : Test plane ι) (u : Fields ι) (x : ℂ) : Prop := ∀ i, (f i).val =ᶠ[𝓝 x] u i

theorem represents_near (h : Represents f u x) : ∀ᶠ z in 𝓝 x, Represents f u z :=
  eventually_all.mpr fun i => eventually_eventually_nhds.mpr (h i)

theorem exists_rep (h : ∀ᶠ z in 𝓝 x, Solves C u z) : ∃ f, Represents f u x := by
  choose f hf using fun i => represent (h.mono fun _ hh => (hh i).1)
  exact ⟨f,hf⟩

theorem Represents.clear (h : Represents f u x) (hu : ∀ᶠ z in 𝓝 x, Solves C u z) : Clear (op C f) x := by
  intro i
  apply away
  filter_upwards [represents_near h,hu] with y he hy
  rw [op_apply]
  change D (f i).val y - _ = 0
  rw [D_eq (he i),(hy i).2]
  exact sub_eq_zero.mpr (Finset.sum_congr rfl fun j _ => congrArg ((C i j).val y * ·) (he j).self_of_nhds.symm)

def witness (u : Fields ι) (x : ℂ) : Test plane ι := Classical.epsilon (fun f => Represents f u x)

def Current.value (u : Fields ι) (x : ℂ) := T.read (witness u x) x

end CauchySystem
end
end ZilberPink.RiemannCover
