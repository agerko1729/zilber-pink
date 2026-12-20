import ZilberPink.GaugeRigidityOrbit
import ZilberPink.AOIdeals
import ZilberPink.AlgebraicSpan

/-!
# Fields of definition of the complex moving ideals

There are only finitely many Lie ideals and the coordinate
bracket has integral structure constants. Consequently
every ideal is spanned by vectors with algebraic entries.
Finitely many conjugates of the filtration-preserving ideal
have zero intersection.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Matrix Set
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z)

def idealCoordinates (J : LieIdeal ℂ (D.movingLie ℂ)) : Submodule ℂ (Vec D.s) :=
  J.toSubmodule.comap (D.movingLieEquiv ℂ).toLinearMap

theorem conjugate_br (σ : ℂ ≃+* ℂ) (u v : Vec D.s) :
    σ ∘ D.E.br ℂ u v = D.E.br ℂ (σ ∘ u) (σ ∘ v) := by
  rw [← D.E.adjoint_mulVec,← D.E.adjoint_mulVec]
  funext k
  change σ (∑ j, (∑ i, (D.E.structureMatrix (Segre.index k j) i : ℂ) * u i) * v j) =
    ∑ j, (∑ i, (D.E.structureMatrix (Segre.index k j) i : ℂ) * σ (u i)) * σ (v j)
  simp only [map_sum,map_mul,map_intCast]

private def pull (S : Submodule ℂ (Vec D.s)) (σ : ℂ ≃+* ℂ) : Submodule ℂ (Vec D.s) where
  carrier := {v | σ ∘ v ∈ S}
  zero_mem' := by
    change σ ∘ (0 : Vec D.s) ∈ S
    rw [show σ ∘ (0 : Vec D.s) = 0 by funext i; exact map_zero σ]
    exact S.zero_mem
  add_mem' ha hb := by
    simpa only [Set.mem_setOf_eq,Function.comp_def,Pi.add_def,Pi.add_apply,map_add] using S.add_mem ha hb
  smul_mem' c v h := by
    simpa only [Set.mem_setOf_eq,Function.comp_def,Pi.smul_def,Pi.smul_apply,smul_eq_mul,map_mul] using S.smul_mem (σ c) h

def pullIdeal (J : LieIdeal ℂ (D.movingLie ℂ)) (σ : ℂ ≃+* ℂ) : LieIdeal ℂ (D.movingLie ℂ) where
  toSubmodule := (D.pull (D.idealCoordinates J) σ).comap (D.movingLieEquiv ℂ).symm.toLinearMap
  lie_mem := by
    intro a b hb
    obtain ⟨u,rfl⟩ := (D.movingLieEquiv ℂ).surjective a
    obtain ⟨v,rfl⟩ := (D.movingLieEquiv ℂ).surjective b
    rw [← D.movingLieEquiv_br]
    change D.movingLieEquiv ℂ (σ ∘ (D.movingLieEquiv ℂ).symm (D.movingLieEquiv ℂ v)) ∈ J at hb
    change D.movingLieEquiv ℂ (σ ∘ (D.movingLieEquiv ℂ).symm (D.movingLieEquiv ℂ (D.E.br ℂ u v))) ∈ J
    rw [LinearEquiv.symm_apply_apply] at hb ⊢
    rw [D.conjugate_br,D.movingLieEquiv_br]
    exact J.lie_mem hb

theorem mem_pullIdeal (J : LieIdeal ℂ (D.movingLie ℂ)) (σ : ℂ ≃+* ℂ) (u : Vec D.s) :
    u ∈ D.idealCoordinates (D.pullIdeal J σ) ↔ σ ∘ u ∈ D.idealCoordinates J := by
  change σ ∘ (D.movingLieEquiv ℂ).symm (D.movingLieEquiv ℂ u) ∈ D.idealCoordinates J ↔ _
  rw [LinearEquiv.symm_apply_apply]

theorem ideal_algebraic (J : LieIdeal ℂ (D.movingLie ℂ)) :
    Submodule.span ℂ {u | u ∈ D.idealCoordinates J ∧ ∀ i, IsAlgebraic ℚ (u i)} = D.idealCoordinates J := by
  haveI := D.isSemisimple_movingLie ℂ
  haveI : Finite (LieIdeal ℂ (D.movingLie ℂ)) := Arithmetic.finite_lie_ideals
  apply span_algebraic_of_finite_orbit
  refine (finite_range (fun I => (D.idealCoordinates I : Set (Vec D.s)))).subset ?_
  rintro _ ⟨σ,rfl⟩
  refine ⟨D.pullIdeal J σ.symm.toRingEquiv,?_⟩
  ext v
  change v ∈ D.idealCoordinates (D.pullIdeal J σ.symm.toRingEquiv) ↔ _
  rw [D.mem_pullIdeal]
  constructor
  · exact fun h => ⟨σ.symm ∘ v,h,funext fun i => σ.apply_symm_apply _⟩
  rintro ⟨u,hu,rfl⟩
  change σ.symm ∘ (σ ∘ u) ∈ D.idealCoordinates J
  rwa [show σ.symm ∘ (σ ∘ u) = u from funext fun i => σ.symm_apply_apply _]

theorem finite_conjugates_invisible : ∃ F : Finset (ℂ ≃+* ℂ), ∀ v : Vec D.s,
    (∀ σ ∈ F, σ ∘ v ∈ D.invisible) → v = 0 := by
  classical
  haveI := D.isSemisimple_movingLie ℂ
  haveI : Finite (LieIdeal ℂ (D.movingLie ℂ)) := Arithmetic.finite_lie_ideals
  let f := D.pullIdeal D.flatIdeal
  let rep : range f → (ℂ ≃+* ℂ) := fun i => i.property.choose
  have hm (i : range f) : f (rep i) = i.val := i.property.choose_spec
  let S := ⨅ σ, D.pull D.invisible σ
  have hS (v : Vec D.s) : v ∈ S ↔ ∀ σ : ℂ ≃+* ℂ, σ ∘ v ∈ D.invisible :=
    Submodule.mem_iInf _
  have he : S = ⊥ := D.invisible_no_rational_subspace
    (fun σ v hv => (hS _).mpr fun τ => (hS _).mp hv (σ.trans τ))
    (fun _ hv => (hS _).mp hv (RingEquiv.refl ℂ))
  refine ⟨(finite_range rep).toFinset,fun v hv => ?_⟩
  change v ∈ (⊥ : Submodule ℂ (Vec D.s))
  rw [← he,hS]
  intro σ
  let i : range f := ⟨f σ,mem_range_self σ⟩
  have hu : v ∈ D.idealCoordinates (f (rep i)) := (D.mem_pullIdeal ..).mpr
    (hv _ ((finite_range rep).mem_toFinset.mpr (mem_range_self i)))
  rw [hm] at hu
  exact (D.mem_pullIdeal ..).mp hu

end
end ZilberPink.Coordinates.Variation.MonodromySplit
