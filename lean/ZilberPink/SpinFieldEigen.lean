import ZilberPink.SpinJetThree
import ZilberPink.HiggsScalarInvariant

/-!
# Field derivatives on a rational rotation eigenline
-/

namespace ZilberPink.Fuchsian.SpinSquare.PointField

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
open scoped Matrix.Norms.Frobenius
open Matrix AffineLine PlaneVariation
variable {r : ℕ} {P : Finset ℂ} {V : Variation (model P) r} {A : ℂ → Mat r}

open Infinitesimal
variable {R : RationalChange r} {v : Vec r} {c : ℂ}

theorem algebraic_eigen (hv : v ≠ 0) (he : R.l.mulVec v = c • v) : IsAlgebraic ℚ c := by
  let A : Module.End ℂ (Vec r) := R.l.mulVecLin
  apply algebraic_of_finite_orbit
  refine A.finite_hasEigenvalue.subset ?_
  rintro _ ⟨σ,rfl⟩
  let f := σ.toRingEquiv
  have hn : f ∘ v ≠ 0 := fun h => hv (funext fun i => f.injective ((congrFun h i).trans (map_zero f).symm))
  have hf := funext (f.toRingHom.map_mulVec R.l v)
  change f ∘ R.l.mulVec v = (R.l.map f).mulVec (f ∘ v) at hf
  rw [he,R.map_l_aut] at hf
  have hm : A (f ∘ v) = σ c • (f ∘ v) := hf.symm.trans (funext fun i => map_mul f _ _)
  exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hm,hn⟩

theorem derivative_eigen (δ : ArithmeticDerivation) (hv : v ≠ 0) (he : R.l.mulVec v = c • v) :
    R.l.mulVec (δ ∘ v) = c • (δ ∘ v) := by
  have hh : δ.mat R.l = 0 := by
    ext i j
    obtain ⟨q,hq⟩ := R.l_rat i j
    change δ (R.l i j) = 0
    rw [←hq]
    exact δ.kills (isAlgebraic_algebraMap q)
  have h := δ.mat_mulVec R.l v
  rw [he,hh,zero_mulVec,zero_add] at h
  rw [←h]
  funext i
  change δ (c * v i) = c * δ (v i)
  rw [δ.leibniz,δ.kills (algebraic_eigen hv he),smul_zero,add_zero,smul_eq_mul]

private theorem commute_of_scalar {E : Mat 3} {R : RationalChange 3} {c : ℂ}
    (h : E * R.l - R.l * E = c • R.l) : E * R.l = R.l * E := by
  have he := congrArg (fun X : Mat 3 => (X * R.v).trace) h
  dsimp only at he
  rw [sub_mul,mul_assoc E,R.lv,mul_one,smul_mul_assoc,R.lv,
    trace_sub,trace_mul_comm (R.l * E),← mul_assoc,R.vl,one_mul,sub_self,
    trace_smul,trace_one,Fintype.card_fin,smul_eq_mul] at he
  have hc : c = 0 := (mul_eq_zero.mp he.symm).resolve_right (by norm_num)
  exact sub_eq_zero.mp (by rw [h,hc,zero_smul])

theorem neutral_eigen {R : RationalChange 3} {v : Vec 3} {B : Mat 3} {a c : ℂ}
    (h : B * R.l - R.l * B = a • R.l) (hv : R.l.mulVec v = c • v) :
    R.l.mulVec (B.mulVec v) = c • B.mulVec v := by
  rw [mulVec_mulVec,←commute_of_scalar h,←mulVec_mulVec,hv,mulVec_smul]

end
end ZilberPink.Fuchsian.SpinSquare.PointField
