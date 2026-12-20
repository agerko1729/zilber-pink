import ZilberPink.SpinFieldEigen
import ZilberPink.SpinCrossMatch

/-!
# Field tangents at two matching ternary periods
-/

namespace ZilberPink.Fuchsian.SpinSquare.PointField

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open AffineLine PlaneVariation
variable {P Q : Finset ℂ} {V : Variation (model P) 3} {W : Variation (model Q) 3}
    {i : Space P} {k : Space Q} {A A' : ℂ → Mat 3} {C : Realization V A} {C' : Realization W A'}
    {j l : Fin 3} {s t x y : ℂ} {R : RationalChange 3}

open Infinitesimal
variable {δ : ArithmeticDerivation} {B B' : ℂ → Mat 3}

theorem change_velocity (δ : ArithmeticDerivation) (R : RationalChange 3) (v : Vec 3) :
    δ ∘ R.l.mulVec v = R.l.mulVec (δ ∘ v) := by
  have h : δ.mat R.l = 0 := by
    ext u z
    obtain ⟨q,hq⟩ := R.l_rat u z
    change δ (R.l u z) = 0
    rw [←hq]
    exact δ.kills (isAlgebraic_algebraMap q)
  rw [δ.mat_mulVec,h,zero_mulVec,zero_add]

theorem scale_velocity (δ : ArithmeticDerivation) (c : ℂ) (w : Vec 3) :
    δ ∘ (c • w) = c • (δ ∘ w) + δ c • w := by
  funext u
  change δ (c * w u) = c * δ (w u) + δ c * w u
  rw [δ.leibniz,smul_eq_mul,smul_eq_mul,mul_comm (w u)]

theorem parallel {v w v' w' : Vec 3} {D E : Mat 3} {a b c e : ℂ}
    (hm : R.l.mulVec v = c • w) (hD : E * R.l - R.l * D = a • R.l)
    (hx : δ x • v' = δ ∘ v + D.mulVec v + b • v)
    (hy : δ y • w' = δ ∘ w + E.mulVec w + e • w) :
    (c * δ y) • w' = δ x • R.l.mulVec v' + (c*(a-b+e) - δ c) • w := by
  have ht := congrArg R.l.mulVec hx
  rw [mulVec_smul,mulVec_add,mulVec_add,mulVec_smul,←change_velocity,hm,scale_velocity] at ht
  have hk : (E*R.l-R.l*D).mulVec v = (a • R.l).mulVec v := congrArg (fun X : Mat 3 => X.mulVec v) hD
  rw [sub_mulVec,←mulVec_mulVec,←mulVec_mulVec,smul_mulVec,hm,mulVec_smul] at hk
  rw [←smul_smul,hy,ht]
  funext u
  have h := congrFun hk u
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at h ⊢
  linear_combination h

end
end ZilberPink.Fuchsian.SpinSquare.PointField
