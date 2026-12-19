import ZilberPink.ACNIndex

/-! The principal subgroup of an integral rational matrix group. -/

namespace ZilberPink.Coordinates.RationalChange

open PrincipalLevel
noncomputable section

variable {r : ℕ} (Γ : Subgroup (RationalChange r)) (hi : ∀ e ∈ Γ, e.integral)

private theorem cast_inj :
    Function.Injective (cast (ι := Fin r) ℂ) :=
  fun _ _ h => Matrix.ext fun i j => Int.cast_injective (congrFun (congrFun h i) j)

include hi in
private theorem exists_integer_hom :
    ∃ A : Γ →* Matrix (Fin r) (Fin r) ℤ, ∀ e, cast ℂ (A e) = e.val.l := by
  have hex (e : Γ) : ∃ A : Matrix (Fin r) (Fin r) ℤ, cast ℂ A = e.val.l := by
    choose A hA using (hi e e.property).1
    exact ⟨A,Matrix.ext hA⟩
  choose A hA using hex
  refine ⟨{ toFun := A, map_one' := cast_inj ?_, map_mul' := fun e f => cast_inj ?_ },hA⟩
  · rw [map_one,hA]
    rfl
  · rw [map_mul,hA,hA,hA]
    rfl

variable (l : ℕ)

def principalGroup : Subgroup (RationalChange r) :=
  (integralKernel (exists_integer_hom Γ hi).choose l).map Γ.subtype

theorem mem_principalGroup (e : RationalChange r) :
    e ∈ principalGroup Γ hi l ↔ e ∈ Γ ∧ e.Principal l := by
  let A := (exists_integer_hom Γ hi).choose
  have he := (exists_integer_hom Γ hi).choose_spec
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨g.property,_,he g,(mem_integralKernel A l g).mp hg⟩
  rintro ⟨hg,B,hB,hL⟩
  let g : Γ := ⟨e,hg⟩
  have heq : A g = B := cast_inj ((he g).trans hB.symm)
  exact ⟨g,(mem_integralKernel A l g).mpr (heq.symm ▸ hL),rfl⟩

theorem principalGroup_le : principalGroup Γ hi l ≤ Γ :=
  fun e he => ((mem_principalGroup Γ hi l e).mp he).1

theorem principalGroup_index [NeZero l] :
    0 < (principalGroup Γ hi l).relIndex Γ ∧ (principalGroup Γ hi l).relIndex Γ ≤ l^(r*r) := by
  let A := (exists_integer_hom Γ hi).choose
  have he : (principalGroup Γ hi l).subgroupOf Γ = integralKernel A l := by
    ext x
    exact ⟨fun ⟨y,hy,h⟩ => (show y = x from Subtype.ext h) ▸ hy,fun h => ⟨x,h,rfl⟩⟩
  rw [Subgroup.relIndex,he]
  exact index_integralKernel A l
end
end ZilberPink.Coordinates.RationalChange
