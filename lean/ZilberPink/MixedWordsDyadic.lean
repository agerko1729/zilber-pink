import ZilberPink.MixedWordsSubstitution
import ZilberPink.MixedWordsOpenOrbit

/-!
# The two-value test for the arithmetic adjoint on the three-point line
-/

namespace ZilberPink.Fuchsian.MixedWords

open Set Coordinates AffineLine Trace Arithmetic Filter
open scoped Topology
noncomputable section

local notation "P" => Fricke.points
variable {r : ℕ} {x : Space P} {V : Variation (model P) r}
  (hx : IsAlgebraic ℚ (planePoint x).val) (D : V.MonodromySplit (smooth P) x)
  (L : Generators (planePoint x)) (hr : D.s = 6)

include hr in
theorem adjoint_of_near (f : ℚ_[2] →+* ℂ)
    (h : ∀ᶠ g in 𝓝 1, IsAlgebraic ℚ (f (substituted hx D.moving.variation L.betti g)) ∧
      IsAlgebraic ℚ (f (substituted hx D.moving.variation (L.betti*L.betti) g))) :
    HasAdjoint algebraic_zero_one hx D := by
  letI : IsAlgClosure ℚ RiemannCover.Kbar := algebraicClosure.isAlgClosure ℚ ℂ
  letI : IsGalois ℚ RiemannCover.Kbar := ⟨⟩
  letI := RiemannCover.compactSpace_galoisGroup algebraic_zero_one hx
  apply (hasAdjoint_iff algebraic_zero_one hx D).mpr
  refine finite_dyadic_near D.moving.variation (smooth P) (galoisAction algebraic_zero_one hx)
    (galoisAction_apply_continuous _ hx) (galoisAction_continuous _ hx) h fun t => ?_
  have hc : {y : ℂ | IsAlgebraic ℚ y}.Countable := by
    refine (countable_iUnion fun i => (HeightBox.scalars_finite i).countable).mono fun y hy => ?_
    exact mem_iUnion.mpr ((HeightBox.exists_scalars_iff _).mpr hy)
  refine (hc.preimage f.injective).mono ?_
  rintro _ ⟨g,hg,rfl⟩
  exact dyadic_algebraic hx D L f hr g hg.1 hg.2 t

theorem substituted_finite (h : HasAdjoint algebraic_zero_one hx D) (t : (model P).Loops x) :
    (range (substituted hx D.moving.variation t)).Finite := by
  have hh := (hasAdjoint_iff algebraic_zero_one hx D).mp h
  refine (hh.image (fun χ => χ (eta _ t))).subset ?_
  rintro _ ⟨g,rfl⟩
  exact ⟨_,mem_range_self g,rfl⟩

theorem near_of_finite (t : (model P).Loops x) (f : ℚ_[2] →+* ℂ)
    (h : (range (substituted hx D.moving.variation t)).Finite) :
    ∀ᶠ g in 𝓝 1, IsAlgebraic ℚ (f (substituted hx D.moving.variation t g)) := by
  filter_upwards [eventually_eq_of_finite (substituted_continuous hx _ t) h 1] with g hg
  rw [hg]
  exact substituted_one _ _ _ _

include hr in
theorem adjoint_iff_near (f : ℚ_[2] →+* ℂ) :
    HasAdjoint algebraic_zero_one hx D ↔ ∀ᶠ g in 𝓝 1,
      IsAlgebraic ℚ (f (substituted hx D.moving.variation L.betti g)) ∧
      IsAlgebraic ℚ (f (substituted hx D.moving.variation (L.betti*L.betti) g)) :=
  ⟨fun h => (near_of_finite hx D _ f (substituted_finite hx D h _)).and
    (near_of_finite hx D _ f (substituted_finite hx D h _)),adjoint_of_near hx D L hr f⟩

include hr in
theorem adjoint_iff :
    HasAdjoint algebraic_zero_one hx D ↔ (range (substituted hx D.moving.variation L.betti)).Finite ∧
      (range (substituted hx D.moving.variation (L.betti*L.betti))).Finite := by
  refine ⟨fun h => ⟨substituted_finite hx D h _,substituted_finite hx D h _⟩,fun h => ?_⟩
  obtain ⟨f⟩ := padic_complex_embedding 2
  exact adjoint_of_near hx D L hr f ((near_of_finite hx D _ f h.1).and (near_of_finite hx D _ f h.2))

end
end ZilberPink.Fuchsian.MixedWords
