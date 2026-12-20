import ZilberPink.SpinArithFrame
import ZilberPink.PermutedCentroid
import ZilberPink.LieDescentFlat
import ZilberPink.LieDescentLocal
import ZilberPink.MRSpan

/-!
# Global horizontal endomorphisms act by scalars on simple moving ideals
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Module Matrix Coordinates Set Function Filter
open scoped Topology
noncomputable section

open AffineLine
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r}
    {z : Space P} (D : V.MonodromySplit (smooth P) z) (J : LieIdeal ℂ (D.movingLie ℂ))

open scoped Matrix.Norms.Frobenius
open PlaneVariation Infinitesimal
variable {δ : ArithmeticDerivation} {i : Space P} {x : ℂ}

namespace ArithFrame

variable {D} (E : ArithFrame D)

variable {B : ℂ → Mat D.s}

theorem central (h : Horizontal P (E.U none) (E.U none) B) (i : Space P) :
    Centroid D (E.C.bettiEnd B i) := by
  let W := D.moving.variation
  let T := E.C.bettiEnd B
  have hz : Centroid D (T z) := by
    intro v
    have hg : W.algebraicMonodromy z ⊆ (Submodule.span ℂ ((fun g : RationalChange D.s => g.l) '' W.monodromyGroup z) :
        Set (Mat D.s)) := fun _ ht => MatrixWords.affine_mem_span ht.2
    symm
    refine Arithmetic.commutes_on_span _ ?_ (lie_subset_submodule hg (D.adjointMap_mem_monodromyLie v))
    rintro _ ⟨_,⟨γ,rfl⟩,rfl⟩
    exact (Variation.transport_end_of_local (E.C.bettiEnd_flat h) γ).symm
  letI := (model P).pathConnected_points
  let γ := PathConnectedSpace.somePath ((model P).point i) ((model P).point z)
  let R := W.transportChange γ
  have hT : T z * R.l = R.l * T i := Variation.transport_end_of_local (E.C.bettiEnd_flat h) γ
  intro u
  have hu : D.E.adjointMap ℂ (R.l.mulVec u) * R.l = R.l * D.E.adjointMap ℂ u := D.flat_bracket γ u
  change T i * _ = _ * T i
  apply ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr R.det_left_ne_zero)).mul_left_cancel
  rw [←mul_assoc,←hT,mul_assoc,←hu,←mul_assoc,(hz _).eq,mul_assoc,hT,←mul_assoc,hu,mul_assoc]

theorem uncenter {G : ℂ → Mat D.s} (h : Horizontal P (E.U none) (E.U none) B)
    (he : B (coord i) = setTrace 0 (G (coord i))) : Centroid D (E.C.bettiEnd G i) := by
  have hj := E.central h i
  let c := (0 - (G (coord i)).trace) / D.s
  have hh : E.C.bettiEnd B i = E.C.bettiEnd G i + c • (1:Mat D.s) := by
    have hu := isUnit_iff_ne_zero.mpr (E.site i).self_of_nhds.2.2.1
    simp only [Realization.bettiEnd,he,setTrace,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,
      (E.C.C i (coord i)).nonsing_inv_mul hu,c]
  intro u
  have ht := (hj u).eq
  rw [hh,add_mul,mul_add,Matrix.mul_smul,Matrix.smul_mul,one_mul,mul_one] at ht
  exact add_right_cancel ht

end ArithFrame

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
