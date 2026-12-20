import ZilberPink.CuspGeneralField
import ZilberPink.CuspGeneralEquation

/-!
# One specialization works for all pairs of singular moduli
-/

namespace ZilberPink.Legendre.CuspGeneral

open AtInfinity Polynomial CuspBranches
noncomputable section

variable {I : Type} [Fintype I] {d e : I → ℕ} {u : I → ℂ} {P Q : Polynomial ℂ} {R : Bivar}

private theorem transfer {B : Subalgebra K ℂ} (f : B →ₐ[K] ℂ) (v : I → B) (S : Polynomial (Polynomial B))
    {x y z : ℂ} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) (hz : IsAlgebraic ℚ z)
    (h : z * product d e (fun i => (v i:ℂ)) x y = value (S.map (mapRingHom B.val.toRingHom)) x y) :
    z * product d e (fun i => f (v i)) x y = value (S.map (mapRingHom f.toRingHom)) x y := by
  let X := algebraMap K B ⟨x,mem_algebraicClosure_iff.mpr hx⟩
  let Y := algebraMap K B ⟨y,mem_algebraicClosure_iff.mpr hy⟩
  let Z := algebraMap K B ⟨z,mem_algebraicClosure_iff.mpr hz⟩
  let L := Z * ∏ i, (X^d i - v i*Y^e i)
  let T := S.eval₂ (evalRingHom Y) X
  have hl (g : B →ₐ[K] ℂ) : g L = z * product d e (fun i => g (v i)) x y := by
    simp only [L,X,Y,Z,map_mul,map_prod,map_sub,map_pow,AlgHom.commutes]
    rfl
  have ht (g : B →ₐ[K] ℂ) : g T = value (S.map (mapRingHom g.toRingHom)) x y := by
    change g.toRingHom _ = _
    rw [show T = S.eval₂ (evalRingHom Y) X from rfl,map_value]
    change value _ (g X) (g Y) = _
    simp only [X,Y,AlgHom.commutes]
    rfl
  have he : L = T := Subtype.ext ((hl B.val).trans (h.trans (ht B.val).symm))
  rw [← hl,he,ht]

theorem Admissible.specialization (h : Admissible d e u P Q R) :
    ∃ (v : I → ℂ) (T : Bivar), Admissible d e v P Q T ∧ (∀ i, IsAlgebraic ℚ (v i)) ∧
      ∀ x y, IsAlgebraic ℚ x → IsAlgebraic ℚ y → value (relation d e u P Q R) x y = 0 →
        value (relation d e v P Q T) x y = 0 := by
  let a := P.leadingCoeff * Q.leadingCoeff
  have ha : a ≠ 0 := mul_ne_zero (leadingCoeff_ne_zero.mpr h.left.1) (leadingCoeff_ne_zero.mpr h.right.1)
  obtain ⟨B,f,v,S,hv,hS⟩ := specialize_coefficients u h.nonzero (rescale a⁻¹ R)
  let w := fun i => f (v i)
  let T := rescale a (S.map (mapRingHom f.toRingHom))
  have hl : Lower d e P.natDegree Q.natDegree T := by
    intro i j hij
    apply h.lower
    intro hz
    have he := congrArg (fun H : Bivar => (H.coeff i).coeff j) hS
    simp only [coeff_map,coeff_rescale,hz,mul_zero] at he
    change ((S.coeff i).map B.val.toRingHom).coeff j = 0 at he
    rw [coeff_map] at he
    have hs : (S.coeff i).coeff j = 0 := Subtype.ext he
    apply hij
    unfold T
    rw [coeff_rescale,coeff_map]
    change a*((S.coeff i).map f.toRingHom).coeff j = 0
    rw [coeff_map,hs,map_zero,mul_zero]
  refine ⟨w,T,⟨h.left_pos,h.right_pos,fun i => (hv i).2.1,h.left,h.right,hl⟩,fun i => (hv i).2.2,?_⟩
  intro x y hx hy he
  rw [value_relation,sub_eq_zero] at he ⊢
  let z := a⁻¹ * (P.eval x * Q.eval y)
  have hz : IsAlgebraic ℚ z := by
    have hz' := (normalized_axis h.left hx).mul (normalized_axis h.right hy)
    rw [div_mul_div_comm,div_eq_inv_mul] at hz'
    exact hz'
  have hh : z * product d e (fun i => (v i:ℂ)) x y = value (S.map (mapRingHom B.val.toRingHom)) x y := by
    rw [funext (fun i => (hv i).1),hS,value_rescale,← he,mul_assoc]
  have hh' := transfer f v S hx hy hz hh
  unfold T
  rw [value_rescale,← hh']
  unfold z w
  rw [← mul_assoc,← mul_assoc a,mul_inv_cancel₀ ha,one_mul]

theorem Admissible.controlled (h : Admissible d e u P Q R) :
    ∃ B : ℕ, ∀ x ∈ exceptional, ∀ y ∈ exceptional,
      value (relation d e u P Q R) (jInvariant x) (jInvariant y) = 0 → Controlled B x y := by
  obtain ⟨v,S,hS,ha,hv⟩ := h.specialization
  obtain ⟨B,hB⟩ := hS.controlled_algebraic ha
  exact ⟨B,fun x hx y hy he =>
    hB x hx y hy (hv _ _ (exceptional_j_algebraic hx) (exceptional_j_algebraic hy) he)⟩

end
end ZilberPink.Legendre.CuspGeneral
