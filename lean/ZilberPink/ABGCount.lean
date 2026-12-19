import ZilberPink.ABGFinite

/-!
# Measurement laws for filtered finite groups

The size of a finite group is its log cardinality. Evaluation
on a grade may have smaller image than the corresponding
grade of the full target. A compatible filtered map gives
the required inclusion.
-/

namespace ZilberPink.DyadicOrbit

noncomputable section

variable {b q : ℕ} {X Y : Fin b → Type} [∀ j, AddCommGroup (X j)] [∀ j, AddCommGroup (Y j)]

variable {G : Type} [AddCommGroup G] (S : Filtration G X)

theorem Filtration.range_le_of_commutes {K : Type} [AddCommGroup K] (T : Filtration K Y)
    (f : G →+ K) (j : Fin b) (u : X j →+ Y j)
    (hj : ∀ v : S.stage j.succ, f v ∈ T.stage j.succ)
    (he : ∀ v, u (S.project j v) = T.project j ⟨f v,hj v⟩) :
    (u.comp (S.project j)).range ≤ (T.project j).range := by
  rintro _ ⟨v,rfl⟩
  exact ⟨⟨f v,hj v⟩,(he v).symm⟩

variable [Finite G] [∀ j, Finite (X j)] [∀ j, Finite (Y j)]

theorem Filtration.kernel_bound (u : Fin q → ∀ j, X j →+ Y j)
    (h : ∀ j, Function.Injective (fun x : X j => fun i => u i j x)) :
    logCard G ≤ ∑ i, ∑ j, logCard ((u i j).comp (S.project j)).range := by
  rw [S.size_eq,Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  let W := fun i => ((u i j).comp (S.project j)).range
  have he (v : (S.project j).range) (i) : u i j v.val ∈ W i := by
    obtain ⟨x,hx⟩ := v.property
    exact ⟨x,congrArg (u i j) hx⟩
  let f : (S.project j).range → (∀ i, W i) := fun v i => ⟨_,he v i⟩
  have hf : Function.Injective f := by
    intro x y he
    exact Subtype.ext (h j (funext fun i => congrArg Subtype.val (congrFun he i)))
  exact (logCard_le hf).trans_eq (logCard_pi (fun i => W i))

def finiteMeasurements {H : Fin q → Type} [∀ i, AddCommGroup (H i)] [∀ i, Finite (H i)]
    (T : ∀ i, Filtration (H i) Y) (V : Fin q → ∀ j, AddSubgroup (Y j))
    (hv : ∀ i j, V i j ≤ ((T i).project j).range) : Measurements q X Y where
  source := logCard G
  push j u := logCard (u.comp (S.project j)).range
  admissible _ := Set.univ
  kernel f _ h := S.kernel_bound f h
  evaluation i j := logCard (V i j)
  target i := logCard (H i)
  grade i := by
    rw [(T i).size_eq]
    refine Finset.sum_le_sum fun j _ => ?_
    exact logCard_le (Set.inclusion_injective (hv i j))


end
end ZilberPink.DyadicOrbit
