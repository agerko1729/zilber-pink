import ZilberPink.AdjointMeridianBlocks
import ZilberPink.FrickeIdealArithmetic
import ZilberPink.FrickeCartanTests

/-! Simultaneous arithmetic connection and dyadic adjoint conclusions in small ranks and on small invariant ideals. -/

namespace ZilberPink.GroupRigidity

open Set Filter Function Matrix Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open AffineLine Trace Arithmetic Fuchsian Fuchsian.FrickeBlock
local notation "P" => Fricke.points
variable {x : Space P} {V : Variation (model P) r}
    (hx : IsAlgebraic ℚ (planePoint x).val) (D : V.MonodromySplit (smooth P) x)

theorem description_small (V : Variation (model P) r) (x : Space P) (hr : r ≤ 3) :
    Nonempty (Description (V.algebraicMonodromy x)) := by
  obtain ⟨T,ht,ho⟩ : ∃ T : Mat r, T.det ≠ 0 ∧ (r = 3 → ∀ A ∈ V.algebraicMonodromy x,
      (FrickeSpin.change T A).transpose * FrickeSpin.change T A = 1) := by
    by_cases h : r = 3
    · subst r
      have h := V.polarized x x (V.covers x)
      let Q := (V.Q x).map (algebraMap ℚ ℂ)
      have hQ : Q.det ≠ 0 := by
        rw [show Q.det = ((V.Q x).det:ℂ) from ((algebraMap ℚ ℂ).map_det _).symm]
        exact_mod_cast h.nondegenerate
      have hS : Q.transpose = Q := by
        change (V.Q x).transpose.map (algebraMap ℚ ℂ) = Q
        rw [FrickeSpin.rank_three_symmetric h]
      obtain ⟨T,ht,he⟩ := FrickeSpin.exists_frame hQ hS
      exact ⟨T,ht,fun _ _ hA => FrickeSpin.change_orthogonal ht he (FrickeSpin.monodromy_isometries x hA).2⟩
    exact ⟨1,by simp,fun he => (h he).elim⟩
  let E : ComplexEmbedding r r := ⟨T,T⁻¹,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht)⟩
  refine ⟨⟨1,fun _ => r,fun _ => E,fun _ => hr,?_,fun _ A _ => (FrickeSpin.commutes ht A).symm,fun _ => ho⟩⟩
  rw [Fin.sum_univ_one]
  exact mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht)

theorem finite_traceOrbit_le_three (hr : r ≤ 3) :
    (traceOrbit (galoisAction algebraic_zero_one hx) (matrixTrace (V.dyadicPi x))).Finite := by
  obtain ⟨L⟩ := description_small V x hr
  obtain ⟨f⟩ := padic_complex_embedding 2
  exact finite_traceOrbit_of_algebraic algebraic_zero_one hx f (algebraic_dyadic_blocks hx L f)

theorem three_point_le_three (hr : r ≤ 3) :
    ArithmeticConnection V ∧ HasAdjoint algebraic_zero_one hx D :=
  ⟨.three_point_le_three V hr,(hasAdjoint_iff_finiteTrace _ hx D).mpr (finite_traceOrbit_le_three hx hr)⟩

theorem three_point_small_monodromy (hm : V.monodromyDimension x ≤ 5) :
    ArithmeticConnection V ∧ HasAdjoint algebraic_zero_one hx D := by
  have hh := V.monodromy_dimensions (smooth P) x
  have hr : D.s ≤ 3 := by rw [D.rank_eq];omega
  exact ⟨.three_point_small_monodromy V x hm,(hasAdjoint_iff _ hx D).mpr (finite_traceOrbit_le_three hx hr)⟩

theorem three_point_ideals (h : InvariantSmallIdeals D x) :
    ArithmeticConnection V ∧ HasAdjoint algebraic_zero_one hx D := by
  obtain ⟨L⟩ := h.description
  exact ⟨.three_point_ideals D x hx h,(hasAdjoint_iff _ hx D).mpr (finite_traceOrbit_blocks hx L)⟩

end
end ZilberPink.GroupRigidity
