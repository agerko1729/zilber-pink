import ZilberPink.ConjugateTannakaDescent
import ZilberPink.ConjugateMovingOriginal

/-!
# Both dyadic and filtered arithmetic conclusions for moving systems
-/

namespace ZilberPink.Fuchsian.FilteredLine

open Coordinates AffineLine Tannakian Arithmetic
noncomputable section

variable {P : Finset ℂ} {s : ℕ} {x : Space P} (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (hx : IsAlgebraic ℚ (planePoint x).val) {W : Variation (model P) s} (D : W.MonodromySplit (smooth P) x)

theorem both_of_joint_restriction {I : Type} {d : I → ℕ} (V : ∀ i, Variation (model P) (d i))
    (E : ∀ i, (V i).MonodromySplit (smooth P) x)
    (hv : ∀ i, HasAdjoint hp hx (E i) ∧ ∃ T, Presents (E i) (E i).moving.variation.label T ∧ Defined P T)
    (H : Subgroup ((model P).Loops x)) (hi : H.FiniteIndex)
    (h : matrixTrace ((W.piMatrices ((model P).point x)).comp H.subtype) ∈
      joint (fun i => ((V i).piMatrices ((model P).point x)).comp H.subtype)) :
    HasAdjoint hp hx D ∧ ∃ T, Presents D D.moving.variation.label T ∧ Defined P T := by
  have hd := fun i => (hasAdjoint_iff_finiteTrace hp hx (E i)).mp (hv i).1
  have ha := fun i => (arithmetic_iff_original (E i) hp).mp (hv i).2
  exact ⟨hasAdjoint_of_finiteTrace hp hx D (W.finite_dyadic_of_joint_restriction (smooth P)
    (galoisAction_apply_continuous hp hx) V hd H hi h),
    (ArithmeticConnection.of_joint_restriction hp V W ha hx H hi h).presentation hp D⟩

variable {r : ℕ} {V : Variation (model P) r}

theorem both_of_virtual_index (hi : Scott.Irreducible (V.piMatrices ((model P).point x)))
    (hr : 0 < rigidityIndex V x)
    (ht : VirtuallyTensorSubquotient (V.piMatrices ((model P).point x)) (W.piMatrices ((model P).point x))) :
    HasAdjoint hp hx D ∧ ∃ T, Presents D D.moving.variation.label T ∧ Defined P T := by
  obtain ⟨E⟩ := V.exists_monodromySplit_smooth (smooth P) x
  obtain ⟨H,hH,h⟩ := ht
  exact both_of_joint_restriction hp hx D (fun _ : Unit => V) (fun _ => E)
    (fun _ => Physical.both_of_original_index hp E hx hi hr) H hH (coefficients_le_joint _ () h.character_mem)

theorem both_of_virtual_rank_two {x : Space Fricke.points} (hx : IsAlgebraic ℚ (planePoint x).val)
    (V : Variation (model Fricke.points) 2) {W : Variation (model Fricke.points) s}
    (D : W.MonodromySplit (smooth Fricke.points) x)
    (ht : VirtuallyTensorSubquotient (V.piMatrices ((model Fricke.points).point x))
      (W.piMatrices ((model Fricke.points).point x))) :
    HasAdjoint algebraic_zero_one hx D ∧ ∃ T, Presents D D.moving.variation.label T ∧ Defined Fricke.points T := by
  obtain ⟨E⟩ := V.exists_monodromySplit_smooth (smooth Fricke.points) x
  obtain ⟨H,hH,h⟩ := ht
  exact both_of_joint_restriction algebraic_zero_one hx D (fun _ : Unit => V) (fun _ => E)
    (fun _ => ⟨hasAdjoint_of_finiteTrace _ hx E (finite_traceOrbit_rank_two hx V),arithmetic_rank_le_two algebraic_zero_one E le_rfl⟩)
    H hH (coefficients_le_joint _ () h.character_mem)

end
end ZilberPink.Fuchsian.FilteredLine
