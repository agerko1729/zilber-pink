import ZilberPink.ODJoin
import ZilberPink.ODLinearize

/-!
# Passing between tensor powers of a vector and of an action
-/

namespace ZilberPink.OrbitDescent

open Set

variable {ι α β : Type}

abbrev Slots (m : ℕ) (α : Type) := Sigma fun _ : Fin m => α

noncomputable def repeated (m : ℕ) (x : Copies ι α β) : Copies ι (Slots m α) (Fin m → β) :=
  joined fun _ : Fin m => x

def readPower (m : ℕ) : Copies ι (Slots m α) (Fin m → β) →ₗ[ℂ] ((Fin m → β × (α → ι)) → ℂ) where
  toFun u j := u (fun k => (j k).1) (fun k => (j k.1).2 k.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem read_repeated (m : ℕ) (x : Copies ι α β) :
    readPower m (repeated m x) = purePower m (Function.uncurry x) := rfl

variable [Fintype ι] [Fintype α] [DecidableEq α]

theorem repeated_act (m : ℕ) (A : Matrix ι ι ℂ) (x : Copies ι α β) :
    repeated m (act A x) = act A (repeated m x) :=
  joined_act (fun _ : Fin m => x) A

noncomputable def orbitSpan (x : Copies ι α β) :=
  Submodule.span ℂ (range fun A : Matrix ι ι ℂ => act A x)

theorem act_mem {x y : Copies ι α β} (h : y ∈ orbitSpan x) (A : Matrix ι ι ℂ) :
    act A y ∈ orbitSpan x := by
  suffices orbitSpan x ≤ (orbitSpan x).comap (act A) from this h
  apply Submodule.span_le.mpr
  rintro _ ⟨B, rfl⟩
  exact Submodule.subset_span ⟨A * B, act_mul A B x⟩

theorem mem_powers {x y : Copies ι α β} {m : ℕ} (h : repeated m y ∈ orbitSpan (repeated m x))
    (v : ι × ι → ℂ) :
    purePower m (values (orbitPoly y) v) ∈ Submodule.span ℂ (purePower m '' range (values (orbitPoly x))) := by
  let S := Submodule.span ℂ (purePower m '' range (values (orbitPoly x)))
  have hh : orbitSpan (repeated m x) ≤ S.comap (readPower m) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨A, rfl⟩
    change readPower m (act A (repeated m x)) ∈ S
    rw [← repeated_act, read_repeated]
    apply Submodule.subset_span
    refine ⟨_, ⟨fun i => A i.1 i.2, ?_⟩, rfl⟩
    rw [values_orbitPoly]
    rfl
  rw [values_orbitPoly, ← read_repeated, repeated_act]
  exact hh (act_mem h _)

end ZilberPink.OrbitDescent
