import ZilberPink.OPSubspaces

/-!
# A linear arrow as a subspace of copies

For an arrow defined on a subspace, add its graph to the
diagram. Moving the graph to its conjugate intertwines the
arrow with its conjugate on the whole source.
-/

namespace ZilberPink.OrbitDescent

variable {ι μ ν : Type} {W : Submodule ℂ ((μ × ι) → ℂ)}
  (T : W →ₗ[ℂ] ((ν × ι) → ℂ))

noncomputable def graphMap : W →ₗ[ℂ] (((μ ⊕ ν) × ι) → ℂ) where
  toFun x i := i.1.elim (fun j => x.val (j,i.2)) (fun j => T x (j,i.2))
  map_add' x y := by
    funext ⟨j,i⟩
    cases j <;> simp
  map_smul' b x := by
    funext ⟨j,i⟩
    cases j <;> simp

variable [Fintype ι] (σ : ArithmeticAut) (A : Matrix ι ι ℂ)

theorem graphMap_eq_conjugate_iff (x y : W) :
    copyAction (μ ⊕ ν) A (graphMap T x) = σ ∘ graphMap T y ↔
      copyAction μ A x.val = σ ∘ y.val ∧ copyAction ν A (T x) = σ ∘ T y := by
  constructor
  · intro h
    constructor
    · funext ⟨j,i⟩
      exact congrFun h (Sum.inl j,i)
    · funext ⟨j,i⟩
      exact congrFun h (Sum.inr j,i)
  · rintro ⟨h,h'⟩
    funext ⟨j,i⟩
    cases j with
    | inl j => exact congrFun h (j,i)
    | inr j => exact congrFun h' (j,i)

theorem moves_graph_iff :
    (((graphMap T).range.map (copyAction (μ ⊕ ν) A)) : Set (((μ ⊕ ν) × ι) → ℂ)) =
      (fun z => σ ∘ z) '' ((graphMap T).range : Set (((μ ⊕ ν) × ι) → ℂ)) ↔
    (W.map (copyAction μ A) : Set ((μ × ι) → ℂ)) = (fun z => σ ∘ z) '' (W : Set ((μ × ι) → ℂ)) ∧
      ∀ x y : W, copyAction μ A x.val = σ ∘ y.val → copyAction ν A (T x) = σ ∘ T y := by
  constructor
  · intro h
    have he (x : W) : ∃ y : W, copyAction μ A x.val = σ ∘ y.val ∧
        copyAction ν A (T x) = σ ∘ T y := by
      have hx : copyAction (μ ⊕ ν) A (graphMap T x) ∈
          (fun z => σ ∘ z) '' ((graphMap T).range : Set (((μ ⊕ ν) × ι) → ℂ)) := by
        rw [← h]
        exact ⟨_, ⟨x,rfl⟩, rfl⟩
      obtain ⟨_, ⟨y,rfl⟩, hy⟩ := hx
      exact ⟨y, (graphMap_eq_conjugate_iff T σ A x y).mp hy.symm⟩
    constructor
    · apply Set.Subset.antisymm
      · rintro _ ⟨x,hx,rfl⟩
        obtain ⟨y,hy,_⟩ := he ⟨x,hx⟩
        exact ⟨y.val, y.property, hy.symm⟩
      · rintro _ ⟨y,hy,rfl⟩
        have hy' : σ ∘ graphMap T ⟨y,hy⟩ ∈
            (((graphMap T).range.map (copyAction (μ ⊕ ν) A)) : Set (((μ ⊕ ν) × ι) → ℂ)) := by
          rw [h]
          exact ⟨_, ⟨_,rfl⟩, rfl⟩
        obtain ⟨_, ⟨x,rfl⟩, hx⟩ := hy'
        exact ⟨x.val, x.property, ((graphMap_eq_conjugate_iff T σ A x ⟨y,hy⟩).mp hx).1⟩
    · intro x y hxy
      obtain ⟨z,hxz,hz⟩ := he x
      have heq : z = y := Subtype.ext (funext fun i => σ.injective (congrFun (hxz.symm.trans hxy) i))
      exact heq ▸ hz
  · rintro ⟨h,he⟩
    apply Set.Subset.antisymm
    · rintro _ ⟨_, ⟨x,rfl⟩, rfl⟩
      have hx : copyAction μ A x.val ∈ (fun z => σ ∘ z) '' (W : Set ((μ × ι) → ℂ)) := by
        rw [← h]
        exact ⟨_, x.property, rfl⟩
      obtain ⟨y,hy,hxy⟩ := hx
      exact ⟨_, ⟨⟨y,hy⟩,rfl⟩, ((graphMap_eq_conjugate_iff T σ A x ⟨y,hy⟩).mpr
        ⟨hxy.symm, he x ⟨y,hy⟩ hxy.symm⟩).symm⟩
    · rintro _ ⟨_, ⟨y,rfl⟩, rfl⟩
      have hy : σ ∘ y.val ∈ (W.map (copyAction μ A) : Set ((μ × ι) → ℂ)) := by
        rw [h]
        exact ⟨_, y.property, rfl⟩
      obtain ⟨x,hx,hxy⟩ := hy
      exact ⟨_, ⟨⟨x,hx⟩,rfl⟩, (graphMap_eq_conjugate_iff T σ A ⟨x,hx⟩ y).mpr
        ⟨hxy, he ⟨x,hx⟩ y hxy⟩⟩

end ZilberPink.OrbitDescent
