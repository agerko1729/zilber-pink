import ZilberPink.GramLeakSection

namespace ZilberPink.GramLeak

open Set Function Filter
open scoped Topology
noncomputable section

open FrameTaylor
def principal (I : Type) [DecidableEq I] (s : ℂ) (d : ℕ) := scale I (fun j : Fin d => s^(d-j.val))

def taylor (I : Type) [DecidableEq I] (s : ℂ) (l : ℕ) := scale I (fun j : Fin l => s^j.val)

open RiemannCover FrameTaylor Matrix
variable {P : Finset ℂ} {n : ℕ} {M : Model P n}
    {G : Type} [Group G] {D : ArithmeticFrame.Deck M G} {h : M.IsArithmetic}
    (A : ArithmeticFrame.Frame D h) {I : Type} [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)
    (x y : M.Ω) (d l : ℕ)

variable (s t : ℂ)

/-- Principal parts in the coordinate (z-p)/s and Taylor modes
in the coordinate (z-q)/t. -/
def circle := taylor I t l * extension A ρ x y d l * principal I s d

theorem circle_read [Finite G] (hp : (M.π y).val ≠ (M.π x).val) (v : Modes I d → ℂ)
    (j : Fin l) (i : I) :
    (circle A ρ x y d l s t).mulVec v (j,i) =
      t^j.val * OrbitDescent.Jet.coeff (fun z =>
        A.meromorphic ρ x ((principal I s d).mulVec v) ((M.S.A.chart y).lift ((M.π y).val+z)) i) j := by
  rw [circle,← mulVec_mulVec,← mulVec_mulVec,extension_read _ _ _ _ _ _ hp,taylor,scale_apply]
  rfl

theorem circle_recover (hs : s ≠ 0) (ht : t ≠ 0) :
    extension A ρ x y d l = taylor I t⁻¹ l * circle A ρ x y d l s t * principal I s⁻¹ d := by
  have h₁ : taylor I t⁻¹ l * taylor I t l = 1 := scale_cancel _ _ fun j => by
    rw [← mul_pow,inv_mul_cancel₀ ht,one_pow]
  have h₂ : principal I s d * principal I s⁻¹ d = 1 := scale_cancel _ _ fun j => by
    rw [← mul_pow,mul_inv_cancel₀ hs,one_pow]
  rw [circle,← Matrix.mul_assoc (taylor _ _ _),← Matrix.mul_assoc (taylor _ _ _),h₁,Matrix.one_mul,
    Matrix.mul_assoc,h₂,Matrix.mul_one]

theorem principal_read (hs : s ≠ 0) (v : Modes I d → ℂ) (z : ℂ) (i : I) :
    z⁻¹^d * polynomial ((principal I s d).mulVec v) z i =
      (z/s)⁻¹^d * polynomial v (z/s) i := by
  unfold polynomial
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [principal,scale_apply,inv_div,div_pow,div_pow,inv_pow,pow_sub₀ _ hs j.isLt.le]
  ring

end
end ZilberPink.GramLeak
