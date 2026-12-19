import ZilberPink.Trace
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.Instances.Matrix

/-!
# A finite-index kernel for continuous substitutions

A dense finitely generated subgroup determines all continuous
representations into a finite discrete monoid. The permutation action
by substitution thus has an open finite-index kernel when substitution
on the generators is continuous in the acting group.
-/

namespace ZilberPink.Trace
noncomputable section

variable {W H F Γ M : Type*} [Group W] [Group F] [TopologicalSpace F]
  [Group Γ] [Monoid M] [TopologicalSpace M]

/-- Continuous representations of the completed word group. -/
abbrev ContinuousReps (F M : Type*) [Group F] [TopologicalSpace F] [Monoid M] [TopologicalSpace M] :=
  {ρ : F →* M // Continuous ρ}

theorem reps_ext [T2Space M] (ι : W →* F) (hι : DenseRange ι)
    (u : H → W) (hu : Subgroup.closure (Set.range u) = ⊤)
    {ρ τ : ContinuousReps F M} (h : ∀ i, ρ.val (ι (u i)) = τ.val (ι (u i))) : ρ = τ := by
  have he : ρ.val.comp ι = τ.val.comp ι := by
    refine MonoidHom.eq_of_eqOn_dense hu ?_
    rintro _ ⟨i,rfl⟩
    exact h i
  apply Subtype.ext
  apply DFunLike.coe_injective
  exact hι.equalizer ρ.property τ.property (congrArg DFunLike.coe he)

theorem finite_continuousReps [Finite H] [Finite M] [T2Space M]
    (ι : W →* F) (hι : DenseRange ι) (u : H → W) (hu : Subgroup.closure (Set.range u) = ⊤) :
    Finite (ContinuousReps F M) :=
  Finite.of_injective (fun ρ : ContinuousReps F M => fun j => ρ.val (ι (u j)))
    (fun _ _ h => reps_ext ι hι u hu (congrFun h))

variable (α : Γ →* MulAut F) (ha : ∀ g, Continuous (α g))

private def precompose (g : Γ) (ρ : ContinuousReps F M) : ContinuousReps F M :=
  ⟨ρ.val.comp (α g).toMonoidHom, ρ.property.comp (ha g)⟩

private theorem precompose_mul (g k : Γ) (ρ : ContinuousReps F M) :
    precompose α ha (g * k) ρ = precompose α ha k (precompose α ha g ρ) := by
  apply Subtype.ext
  apply MonoidHom.ext
  intro x
  change ρ.val (α (g*k) x) = ρ.val (α g (α k x))
  rw [map_mul]
  rfl

private theorem precompose_one (ρ : ContinuousReps F M) : precompose α ha 1 ρ = ρ := by
  apply Subtype.ext
  apply MonoidHom.ext
  intro x
  change ρ.val (α 1 x) = ρ.val x
  rw [map_one]
  rfl

def substitutions : Γ →* Equiv.Perm (ContinuousReps F M) where
  toFun g :=
    { toFun := precompose α ha g⁻¹
      invFun := precompose α ha g
      left_inv := fun ρ => by rw [← precompose_mul, inv_mul_cancel, precompose_one]
      right_inv := fun ρ => by rw [← precompose_mul, mul_inv_cancel, precompose_one] }
  map_one' := by
    apply Equiv.ext
    intro ρ
    change precompose α ha 1⁻¹ ρ = ρ
    rw [inv_one, precompose_one]
  map_mul' g k := by
    apply Equiv.ext
    intro ρ
    change precompose α ha (g*k)⁻¹ ρ = precompose α ha g⁻¹ (precompose α ha k⁻¹ ρ)
    rw [mul_inv_rev, precompose_mul]

def substitutionKernel (M : Type*) [Monoid M] [TopologicalSpace M] : Subgroup Γ :=
  (substitutions (M := M) α ha).ker

theorem fixed_of_mem_substitutionKernel {g : Γ} (hg : g ∈ substitutionKernel α ha M)
    (ρ : F →* M) (hρ : Continuous ρ) (x : F) : ρ (α g⁻¹ x) = ρ x := by
  change substitutions α ha g = 1 at hg
  exact congrArg (fun e : Equiv.Perm (ContinuousReps F M) => (e ⟨ρ,hρ⟩).val x) hg

theorem finiteIndex_substitutionKernel [Finite H] [Finite M] [T2Space M]
    (ι : W →* F) (hι : DenseRange ι) (u : H → W) (hu : Subgroup.closure (Set.range u) = ⊤) :
    (substitutionKernel α ha M).FiniteIndex := by
  haveI := finite_continuousReps (M := M) ι hι u hu
  exact Subgroup.finiteIndex_ker _

theorem isOpen_substitutionKernel [Finite H] [Finite M] [DiscreteTopology M] [TopologicalSpace Γ]
    (ι : W →* F) (hι : DenseRange ι) (u : H → W) (hu : Subgroup.closure (Set.range u) = ⊤)
    (hc : ∀ i, Continuous (fun g => α g⁻¹ (ι (u i)))) :
    IsOpen (substitutionKernel α ha M : Set Γ) := by
  haveI := finite_continuousReps (M := M) ι hι u hu
  have eq : (substitutionKernel α ha M : Set Γ) =
      ⋂ (ρ : ContinuousReps F M) (i : H), {g | ρ.val (α g⁻¹ (ι (u i))) = ρ.val (ι (u i))} := by
    ext g
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · exact fun hg ρ i => fixed_of_mem_substitutionKernel α ha hg ρ.val ρ.property _
    · intro hg
      change substitutions α ha g = 1
      exact Equiv.ext fun ρ => reps_ext ι hι u hu (hg ρ)
  rw [eq]
  exact isOpen_iInter_of_finite fun ρ => isOpen_iInter_of_finite fun i =>
    (isOpen_discrete {ρ.val (ι (u i))}).preimage (ρ.property.comp (hc i))

end
end ZilberPink.Trace
