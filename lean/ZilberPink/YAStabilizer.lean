import ZilberPink.YAAction
import ZilberPink.YALevel

/-!
# Stabilizers of finite pointed systems

We allow an arbitrary group mapping into the initial substitution kernel.
The index of the stabilizer is exactly the number of reduced tuples
in the orbit under this group.
-/

namespace ZilberPink.Trace.Markings
open Matrix
noncomputable section

variable {W F H D T Γ G : Type*} [Group W] [Group F] [TopologicalSpace F] [Group Γ] [Group G]
  [Fintype D] [DecidableEq D] [Fintype T] (M : Markings W F H D T Γ)

def level (m : ℕ) (x : M.State) := reduce (red m) x.full

theorem level_eq_iff {m : ℕ} {x y : M.State} :
    M.level m x = M.level m y ↔ Agree (red m) M.u (M.ordinary x) (M.ordinary y) := by
  constructor
  · intro h
    exact ⟨fun j => congrArg (fun X => X.row j) h, fun i => congrArg (fun X => X.P (M.ι (M.u i))) h⟩
  · intro h
    exact pointed_ext (MonoidHom.ext (M.red_of_agree h)) (funext h.1)

theorem level_smul (m : ℕ) (g : M.kernel) (x : M.State) :
    M.level m (g • x) = rebase (M.level m x) (M.subst g) (reduceUnit (red m) (M.change g x)) :=
  reduce_rebase _ _ _ _

theorem level_change (m : ℕ) (g : M.kernel) (x : M.State) :
    (reduceUnit (red m) (M.change g x) : Matrix D D (ZMod (2^m))) =
      basisMatrix M.e (M.ι ∘ M.w) (fun i j => red m (M.b i j)) (M.level m x) (M.subst g) := by
  change (red m).mapMatrix (M.change g x : Matrix D D ℤ_[2]) = _
  rw [M.change_val, basis, reduce_basis]
  rfl

theorem level_comp (g : M.kernel) {m : ℕ} {x y : M.State} (h : M.level m x = M.level m y) :
    M.level m (g • x) = M.level m (g • y) := by
  have he : reduceUnit (red m) (M.change g x) = reduceUnit (red m) (M.change g y) := by
    apply Units.ext
    rw [M.level_change, M.level_change, h]
  rw [M.level_smul, M.level_smul, he, h]

variable (p : G →* M.kernel) (x : M.State) (m : ℕ)

def stabilizer : Subgroup G where
  carrier := {g | M.level m (p g • x) = M.level m x}
  one_mem' := by simp
  mul_mem' := by
    intro g k hg hk
    change M.level m (p (g*k) • x) = _
    rw [map_mul, mul_smul, M.level_comp (p g) hk, hg]
  inv_mem' := by
    intro g hg
    change M.level m (p g⁻¹ • x) = _
    rw [map_inv, ← M.level_comp (p g)⁻¹ hg, inv_smul_smul]

theorem quotient_eq_iff (g k : G) :
    (g : G ⧸ M.stabilizer p x m) = k ↔
      digits m (entries M.u (M.ordinary (p g • x))) =
        digits m (entries M.u (M.ordinary (p k • x))) := by
  rw [← agree_iff, ← M.level_eq_iff, QuotientGroup.eq]
  change M.level m (p (g⁻¹*k) • x) = M.level m x ↔ _
  rw [map_mul, map_inv, mul_smul]
  constructor
  · intro h
    simpa using (M.level_comp (p g) h).symm
  · intro h
    simpa using M.level_comp (p g)⁻¹ h.symm

def orbitEquiv : (G ⧸ M.stabilizer p x m) ≃
    Set.range (fun g : G => digits m (entries M.u (M.ordinary (p g • x)))) := by
  let f := fun g : G => digits m (entries M.u (M.ordinary (p g • x)))
  let L : (G ⧸ M.stabilizer p x m) → Set.range f := fun a => ⟨f a.out,a.out,rfl⟩
  refine Equiv.ofBijective L ⟨?_,?_⟩
  · intro a b h
    exact (Quotient.out_eq a).symm.trans
      (((M.quotient_eq_iff p x m _ _).mpr (congrArg Subtype.val h)).trans (Quotient.out_eq b))
  · rintro ⟨_,g,rfl⟩
    exact ⟨g,Subtype.ext ((M.quotient_eq_iff p x m _ _).mp (Quotient.out_eq _))⟩

theorem stabilizer_index : (M.stabilizer p x m).index =
    Nat.card (Set.range (fun g : G => digits m (entries M.u (M.ordinary (p g • x))))) :=
  Nat.card_congr (M.orbitEquiv p x m)

instance [Fintype H] : (M.stabilizer p x m).FiniteIndex := by
  haveI := Finite.of_injective (M.orbitEquiv p x m) (M.orbitEquiv p x m).injective
  exact Subgroup.finiteIndex_of_finite_quotient

theorem index_le [Fintype H] {n : ℕ} (h : n ≤ m)
    (hf : ∀ g : G, Agree (red n) M.u (M.ordinary (p g • x)) (M.ordinary x)) :
    (M.stabilizer p x m).index ≤
      2 ^ ((Fintype.card H * Fintype.card D ^ 2 + Fintype.card D) * (m - n)) := by
  rw [M.stabilizer_index]
  exact tuple_orbit_bound h hf

end
end ZilberPink.Trace.Markings
