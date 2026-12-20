import ZilberPink.HeckeSurfaceArithmetic

/-!
# Arithmeticity of an independent three-slot projection
-/

namespace ZilberPink.Legendre.DisjointCusp

open Set Function Coordinates Factors ModelObj AffineLine TriangleCusp
noncomputable section

def projection {k l : ℕ} (r : Fin l → Fin k) : (power k).X → (power l).X :=
  select (S:=power k) (origin.slot line k) r

theorem projection_regular {k l : ℕ} (r : Fin l → Fin k) : (power k).M.RegularInCharts (power l).M (projection r) :=
  select_regular (origin.slot_regular line k) r

theorem projection_values {k l : ℕ} (r : Fin l → Fin k) (x : (power k).X) :
    values (origin.slot line l) (projection r x) = values (origin.slot line k) x ∘ r :=
  select_values r x

theorem projection_act {k l : ℕ} (r : Fin l → Fin k) (σ : ArithmeticAut) (x : (power k).X) :
    projection r ((stable k).act σ x) = (stable l).act σ (projection r x) := by
  apply origin.power_ext line (Subsingleton.elim ..)
  intro i
  apply coord_injective
  change values (origin.slot line l) _ i = values (origin.slot line l) _ i
  rw [projection_values,(ordinary_parameters l).equivariant,projection_values,comp_apply,comp_apply,
    (ordinary_parameters k).equivariant]

theorem image_projection {k l : ℕ} {I : Type} {S : ModelObj} {f : I → S.X → Space twice}
    (hf : ∀ i, S.M.RegularInCharts line.M (f i)) (Y : Subvariety S.X) (e : Fin k → I) (r : Fin l → Fin k) :
    (projection_regular r).imageClosure ((select_regular hf e).imageClosure Y) = (select_regular hf (e ∘ r)).imageClosure Y := by
  have he (x : S.X) : projection r (select f e x) = select f (e ∘ r) x := by
    apply origin.power_ext line (Subsingleton.elim ..)
    intro j
    apply coord_injective
    change values (origin.slot line l) _ j = values (origin.slot line l) _ j
    rw [projection_values,select_values,select_values]
    rfl
  let C := (select_regular hf (e ∘ r)).imageClosure Y
  let D := (select_regular hf e).imageClosure Y
  have h : (D : Set (power k).X) ⊆ projection r ⁻¹' (C : Set (power l).X) := by
    apply closure_minimal _ (C.isClosed.preimage (projection_regular r).continuous)
    rintro _ ⟨x,hx,rfl⟩
    change projection r (select f e x) ∈ (C : Set (power l).X)
    rw [he]
    exact subset_closure ⟨x,hx,rfl⟩
  refine le_antisymm (closure_minimal (image_subset_iff.mpr h) C.isClosed) ?_
  apply closure_minimal _ ((projection_regular r).imageClosure D).isClosed
  rintro _ ⟨x,hx,rfl⟩
  exact subset_closure ⟨select f e x,subset_closure ⟨x,hx,rfl⟩,he x⟩

theorem exists_triple {C : Subvariety (power 4).X} (hd : sdim C = 1) (ha : (joint 4).V.data.a C = 4) :
    ∃ r : Fin 3 → Fin 4, sdim ((projection_regular r).imageClosure C) = 1 ∧
      (joint 3).V.data.a ((projection_regular r).imageClosure C) = 3 := by
  letI := (power 4).M.t1
  letI := (power 3).M.t1
  obtain ⟨x,hx,hf⟩ := free_of_full ha
  have hn : ¬ (C : Set (power 4).X) ⊆ {x} := by
    intro hh
    have ht := (sdim_strictMono (power 4).smooth.1).monotone (show C ≤ ZilberPink.point x from hh)
    rw [hd,(power 4).point_dim] at ht
    omega
  obtain ⟨y,hy,hn⟩ := not_subset.mp hn
  obtain ⟨i,hi⟩ : ∃ i, values (origin.slot line 4) y i ≠ values (origin.slot line 4) x i := by
    by_contra! hh
    exact hn (origin.power_ext line (Subsingleton.elim ..) (fun i => coord_injective (hh i)))
  let r : Fin 3 → Fin 4 := Equiv.swap 0 i ∘ Fin.castSucc
  have hr : Injective r := (Equiv.swap 0 i).injective.comp (Fin.castSucc_injective 3)
  have hr' : r 0 = i := Equiv.swap_apply_left 0 i
  let D := (projection_regular r).imageClosure C
  have h₁ : ZilberPink.point (projection r x) < D := by
    have hx' : projection r x ∈ (D : Set (power 3).X) := subset_closure ⟨x,hx,rfl⟩
    have hy' : projection r y ∈ (D : Set (power 3).X) := subset_closure ⟨y,hy,rfl⟩
    refine lt_of_le_of_ne (singleton_subset_iff.mpr hx') fun he => ?_
    rw [←he] at hy'
    have hh := congrArg (fun y => values (origin.slot line 3) y 0) (show projection r y = projection r x from hy')
    simp only [projection_values,Function.comp_apply,hr'] at hh
    exact hi hh
  have hD : sdim D ≤ 1 := ((projection_regular r).sdim_imageClosure_le C).trans hd.le
  have hD' := sdim_strictMono (power 3).smooth.1 h₁
  rw [(power 3).point_dim] at hD'
  have he : sdim D = 1 := by omega
  exact ⟨r,he,select_full C (origin.slot_regular line 4) r ⟨x,hx,hf.restrict hr⟩⟩

end
end ZilberPink.Legendre.DisjointCusp
