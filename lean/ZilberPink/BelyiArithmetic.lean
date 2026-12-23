import ZilberPink.BelyiModel
import ZilberPink.BelyiPass
import ZilberPink.AAGCurveDefs
import ZilberPink.BelyiLine
import ZilberPink.AALCurveProjection

/-!
# Arithmetic curve projection from the Belyi polynomial
-/

/-!
## The punctured polynomial covering as a curve projection
-/

/-!
## A monic relation over the polynomial parameter
-/

namespace ZilberPink.Belyi

open Function Set Polynomial
noncomputable section

theorem exists_monic (p : Polynomial ℂ) (hp : 0 < p.natDegree) :
    ∃ q : Polynomial (Polynomial ℂ), q.Monic ∧ ∀ z : ℂ, q.eval₂ (evalRingHom (p.eval z)) z = 0 := by
  let a := p.leadingCoeff⁻¹
  have ha : a ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp))
  let f := p * C a
  have hm : f.Monic := monic_mul_leadingCoeff_inv (ne_zero_of_natDegree_gt hp)
  let g := f.map (C : ℂ →+* Polynomial ℂ)
  let t := X * C a
  have hh : 0 < g.natDegree := by
    rw [show g.natDegree = f.natDegree from hm.natDegree_map _, show f.natDegree = p.natDegree from natDegree_mul_C ha]
    exact hp
  refine ⟨g - C t,(hm.map _).sub_of_left (degree_lt_degree (by simpa only [natDegree_C] using hh)),?_⟩
  intro z
  have he : (evalRingHom (p.eval z)).comp C = RingHom.id ℂ := by ext; simp
  simp [g,f,t,eval₂_map,he]
  ring

end
end ZilberPink.Belyi

/-! ## The curve projection -/

namespace ZilberPink.Coordinates.AffineLine

open Function Set Polynomial Belyi
noncomputable section

open Filter
open scoped Topology

namespace PolynomialCover

variable {P Q : Finset ℂ} (C : PolynomialCover P Q)

theorem local_form (x : Space P) : ∃ b : ℂ → Vec 2, AnalyticAt ℂ b (coord (C.f x)) ∧
    (model P).Near x (fun y => (model P).chart 0 y = b (coord (C.f y))) := by
  have hn : value C.poly.derivative (coord x) ≠ 0 :=
    fun h => coord_notMem (C.f x) (C.pass.mem (.inr h))
  let p := lifted C.poly
  have hd : deriv p.eval (coord x) ≠ 0 := by
    rw [(p.hasDerivAt (coord x)).deriv,show p.derivative.eval (coord x) = _ from lifted_deriv C.poly _]
    exact hn
  have ha : AnalyticAt ℂ p.eval (coord x) := analyticAt_id.aeval_polynomial p
  obtain ⟨b,hb,he⟩ : ∃ b : ℂ → ℂ, AnalyticAt ℂ b (p.eval (coord x)) ∧
      ∀ᶠ y in 𝓝 (coord x), b (p.eval y) = y :=
    ⟨_,ha.analyticAt_localInverse hd,ha.hasStrictDerivAt.eventually_left_inverse hd⟩
  have hz (y : Space P) : p.eval (coord y) = coord (C.f y) := lifted_eval _ _
  refine ⟨fun z => ![1,b z],?_,?_⟩
  · apply analyticAt_pi_iff.mpr
    intro i
    fin_cases i
    · exact analyticAt_const
    · exact hz x ▸ hb
  apply ((model P).eventually_point_iff x (fun y => (model P).chart 0 ((model P).value y) =
    ![1,b (coord (C.f ((model P).value y)))])).mp
  have ht : Continuous (fun w : (model P).Points => coord ((model P).value w)) :=
    continuous_subtype_val.comp (classicalLine P).symm.continuous
  filter_upwards [(ht.tendsto ((model P).point x)).eventually he] with y hy
  funext i
  fin_cases i
  · simp
  · simpa [hz] using hy.symm

def relations : Set (MvPolynomial (Fin 2) ℂ) := {MvPolynomial.X 0 - 1}

theorem image (v : Vec 2) : v ∈ range ((model P).chart 0) ↔
    (∀ p ∈ relations, MvPolynomial.eval v p = 0) ∧ MvPolynomial.eval v C.param ∉ Q := by
  have he : (∀ p ∈ relations, MvPolynomial.eval v p = 0) ↔ v 0 = 1 := by simp [relations,sub_eq_zero]
  rw [he,C.eval_param,← C.mem]
  constructor
  · rintro ⟨x,rfl⟩
    simp [coord_notMem]
  rintro ⟨h₀,h₁⟩
  refine ⟨of (v 1) h₁,?_⟩
  ext i
  fin_cases i <;> simp [h₀]

theorem monic (i : Fin 2) : ∃ q : Polynomial (Polynomial ℂ), q.Monic ∧
    ∀ x : Space P, q.eval₂ (evalRingHom (coord (C.f x))) ((model P).chart 0 x i) = 0 := by
  fin_cases i
  · exact ⟨X - Polynomial.C 1,monic_X_sub_C _,by simp⟩
  obtain ⟨p,hp,he⟩ := exists_monic (lifted C.poly) (by simpa [lifted] using C.pass.1)
  refine ⟨p,hp,fun x => ?_⟩
  simpa [lifted_eval,f] using he (coord x)

def projection : (model P).CurveProjection Q where
  f := C.f
  regular := C.regular
  cover := C.cover
  onto := C.onto
  finite := C.finite
  j := 0
  coord_ne := by simp
  local_form := C.local_form
  param := C.param
  parameter := C.parameter
  relations := relations
  image := C.image
  monic := C.monic

end PolynomialCover
end
end ZilberPink.Coordinates.AffineLine

/-! ## Arithmeticity of the projection -/

namespace ZilberPink.Coordinates.AffineLine

open Function Set Polynomial Belyi
noncomputable section

namespace PolynomialCover

variable {P Q : Finset ℂ} (C : PolynomialCover P Q)

private theorem map_lifted (p : Polynomial ℚ) :
    aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) (lifted p) =
      MvPolynomial.map (algebraMap ℚ ℂ) (aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [lifted,Polynomial.map_add,map_add] at *
    rw [hp,hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp [lifted]

theorem arithmetic (hQ : ∀ z ∈ Q, IsAlgebraic ℚ z) : C.projection.Arithmetic := by
  refine ⟨stable_of_algebraic (fun _ hx => algebraic_of_value C.pass.1 (hQ _ ((C.mem _).mp hx))),hQ,?_⟩
  intro e
  change IsAlgebraic ℚ (C.param.coeff e)
  rw [param,map_lifted,MvPolynomial.coeff_map]
  exact isAlgebraic_algebraMap _

end PolynomialCover

theorem exists_belyi_projection (P : Finset ℂ) (hP : ∀ t ∈ P, IsAlgebraic ℚ t) :
    ∃ Q : Finset ℂ, P ⊆ Q ∧ (∀ t ∈ Q, IsAlgebraic ℚ t) ∧
      ∃ G : (model Q).CurveProjection {0,1}, G.Arithmetic := by
  obtain ⟨Q,hQ,ha,⟨C⟩⟩ := exists_belyi_cover P hP
  refine ⟨Q,hQ,ha,C.projection,C.arithmetic ?_⟩
  intro t ht
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl | rfl
  · exact isAlgebraic_zero
  · exact isAlgebraic_one

end
end ZilberPink.Coordinates.AffineLine
