import ZilberPink.ACNClosed
import ZilberPink.ACNGeneric

/-!
# The geometric part of the arithmetic fiber test

Integral matrices are taken in the reference lattice.
The principal condition can equally be imposed before
the integral marking change. The closure condition refers
to the dyadic matrix topology.
-/

namespace ZilberPink.Coordinates.Variation.GenericMark

open PrincipalLevel Tensor Set
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {z : X} {Z : Subvariety X} (s : V.GenericMark z Z)
    {Γ : Type} [Group Γ] {τ : Γ →* Matrix (Fin r) (Fin r) ℤ_[2]} {Δ : Subgroup Γ} {d : ℕ}

def principalMatrices (L : Set (RationalChange r)) (d : ℕ) : Set (Matrix (Fin r) (Fin r) ℤ) :=
  {A | AtLevel d A ∧ ∃ e ∈ L, cast ℂ A = s.e.act e.l}

def InLoopClosure (L : Set (RationalChange r)) (d : ℕ)
    (τ : Γ →* Matrix (Fin r) (Fin r) ℤ_[2]) (Δ : Subgroup Γ) : Prop :=
  ∀ g ∈ Δ, τ g ∈ closure (cast ℤ_[2] '' s.principalMatrices L d)

theorem principal_of_matrix {e : RationalChange r} {A : Matrix (Fin r) (Fin r) ℤ}
    (hl : AtLevel d A) (he : cast ℂ A = s.e.act e.l) : e.Principal d :=
  (RationalChange.principal_conjugate_iff s.integral).mp ⟨A,he,hl⟩

theorem geometric_of_principal {L : Set (RationalChange r)}
    (hL : ∀ e ∈ L, e.Principal d → s.e.act e.l ∈ s.group) (hc : s.InLoopClosure L d τ Δ) :
    ∀ g ∈ Δ, (τ g).map (algebraMap ℤ_[2] ℚ_[2]) ∈ RationalLocus.points ℚ_[2] s.group := by
  intro g hg
  refine RationalLocus.mem_of_integral_closure τ s.rational ?_ g (hc g hg)
  rintro A ⟨hl,e,he,hA⟩
  rw [hA]
  exact hL e he (s.principal_of_matrix hl hA)

def relativeLoops : Set (RationalChange r) :=
  {e | ∃ γ : Path (M.point s.x) (M.point s.x), ParametrizedAlong Z γ ∧ V.transportChange γ = e}

theorem geometric_of_relative (hd : d = 3 ∨ d = 4) (hc : s.InLoopClosure s.relativeLoops d τ Δ) :
    ∀ g ∈ Δ, (τ g).map (algebraMap ℤ_[2] ℚ_[2]) ∈ RationalLocus.points ℚ_[2] s.group := by
  refine s.geometric_of_principal ?_ hc
  rintro _ ⟨γ,hγ,rfl⟩ hp
  exact s.principal_along hγ hd hp

end
end ZilberPink.Coordinates.Variation.GenericMark
