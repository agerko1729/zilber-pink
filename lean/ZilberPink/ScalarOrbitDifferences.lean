import ZilberPink.ScalarOrbitWords

/-! Finite divided trace reductions for every continuous character of a prescribed rank. -/

namespace ZilberPink.ScalarOrbit

open Set Filter Function Arithmetic Trace
open scoped Topology
noncomputable section

variable {r : ℕ} {G Γ Y : Type} [Group G] [Group Γ] [Group Y] [TopologicalSpace Y]

/-- All normalized differences modulo four, over all integral dyadic
representations of the prescribed rank with continuous traces. -/
def differences (Y : Type) [Group Y] [TopologicalSpace Y] (r : ℕ) : Set (Y → ZMod (2^2)) :=
  {f | ∃ (a b : Rep Y r) (n : ℕ) (h : Y → ℤ_[2]), Continuous h ∧
    (∀ y, 2^n * h y = (a y).trace - (b y).trace) ∧ ∀ y, f y = red 2 (h y)}

theorem compose {f : Y → ZMod (2^2)} (hf : f ∈ differences Y r)
    (g : MulAut Y) (hc : Continuous g) : f ∘ g ∈ differences Y r := by
  obtain ⟨a,b,n,h,hh,he,hr⟩ := hf
  exact ⟨a.comp g.toMonoidHom,b.comp g.toMonoidHom,n,h ∘ g,hh.comp hc,fun y => he _,fun y => hr _⟩

variable (i : G →* Y) (hd : DenseRange i) {S : Set G} (hg : Submonoid.closure S = ⊤)

include hd hg in
theorem read_inj : InjOn (fun f : Y → ZMod (2^2) => fun w : Energy.tests S (4*r^2) => f (i w))
    (differences Y r) := by
  rintro f ⟨a,b,n,u,hu,h₁,hf⟩ g ⟨c,d,p,v,hv,h₂,hg'⟩ h
  have he : red 2 ∘ u = red 2 ∘ v := by
    apply hd.equalizer ((continuous_red _).comp hu) ((continuous_red _).comp hv)
    funext w
    apply normalized_test (a := a.comp i) (b := b.comp i) (c := c.comp i) (d := d.comp i)
      (f := u ∘ i) (g := v ∘ i) hg (fun t => h₁ (i t)) (fun t => h₂ (i t)) _ w
    intro t ht
    exact (hf _).symm.trans ((congrFun h ⟨t,ht⟩).trans (hg' _))
  exact funext fun y => (hf y).trans ((congrFun he y).trans (hg' y).symm)

include hd hg in
theorem finite_differences (hs : S.Finite) :
    (differences Y r).Finite ∧ (differences Y r).ncard ≤ 4^(Energy.tests S (4*r^2)).ncard := by
  classical
  letI := (Energy.finite_tests hs (4*r^2)).fintype
  let f := fun u : differences Y r => fun w : Energy.tests S (4*r^2) => u.val (i w)
  have hi : Injective f := fun u v he => Subtype.ext (read_inj i hd hg u.property v.property he)
  letI := Finite.of_injective f hi
  refine ⟨Set.toFinite _,(Nat.card_le_card_of_injective f hi).trans_eq ?_⟩
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card,←Nat.card_eq_fintype_card]
  rfl

variable (α : Γ →* MulAut Y) (hc : ∀ b, Continuous (α b))

/-- A single finite permutation action for all systems of the given rank. -/
def perm (r : ℕ) : Γ →* Equiv.Perm (differences Y r) where
  toFun g :=
    { toFun := fun f => ⟨_,compose f.property (α g⁻¹) (hc _)⟩
      invFun := fun f => ⟨_,compose f.property (α g) (hc _)⟩
      left_inv := by
        intro f
        apply Subtype.ext
        funext y
        change f.val (α g⁻¹ (α g y)) = f.val y
        rw [map_inv]
        exact congrArg f.val ((α g).symm_apply_apply _)
      right_inv := by
        intro f
        apply Subtype.ext
        funext y
        change f.val (α g (α g⁻¹ y)) = f.val y
        rw [map_inv]
        exact congrArg f.val ((α g).apply_symm_apply _) }
  map_one' := by
    ext f y
    change f.val (α 1⁻¹ y) = f.val y
    rw [inv_one,map_one]
    rfl
  map_mul' := by
    intro g h
    ext f y
    change f.val (α (g*h)⁻¹ y) = f.val (α h⁻¹ (α g⁻¹ y))
    rw [mul_inv_rev,map_mul]
    rfl

theorem invariant {b : Γ} (hb : b ∈ (perm α hc r).ker) {f : Y → ZMod (2^2)}
    (hf : f ∈ differences Y r) (y : Y) : f (α b y) = f y := by
  have h : perm α hc r b⁻¹ = 1 := (perm α hc r).ker.inv_mem hb
  have he := congrArg (fun e : Equiv.Perm (differences Y r) => (e ⟨f,hf⟩).val y) h
  change f (α b⁻¹⁻¹ y) = f y at he
  rwa [inv_inv] at he

include hd hg in
theorem index_bound (hs : S.Finite) (r : ℕ) :
    (perm α hc r).ker.FiniteIndex ∧ (perm α hc r).ker.index ≤ (4^(Energy.tests S (4*r^2)).ncard).factorial := by
  classical
  obtain ⟨hf,hh⟩ := finite_differences (r := r) i hd hg hs
  letI := hf.fintype
  refine ⟨Subgroup.finiteIndex_ker _,?_⟩
  rw [Subgroup.index_ker]
  calc
    _ ≤ Nat.card (Equiv.Perm (differences Y r)) := Nat.card_le_card_of_injective _ Subtype.val_injective
    _ = (differences Y r).ncard.factorial := by
      rw [Nat.card_eq_fintype_card,Fintype.card_perm,←Nat.card_eq_fintype_card]
      rfl
    _ ≤ _ := Nat.factorial_le hh

end
end ZilberPink.ScalarOrbit
