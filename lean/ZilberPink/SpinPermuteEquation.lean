import ZilberPink.SpinPermuteCoordinates
import ZilberPink.SpinPermuteSpecialization

/-! An arithmetic equation separating a proper closed input in affine coordinates. -/

namespace ZilberPink.Coordinates.ScalarIncidence

open Set Function Filter
open scoped Topology
noncomputable section

open AffinePrincipal
variable {d : ℕ} {p : PrimeChart.Pol d} (hp : p ≠ 0)

local notation "K" => algebraicClosure ℚ ℂ
local notation "R" => MvPolynomial (Fin d) K
open MvPolynomial Specialization

private theorem eval_chart {q : PrimeChart.Pol (d+1)} {k : ℕ} (hq : q.IsHomogeneous k) (x : part p) :
    eval (Fin.cons 1 (vec p x)) q = 0 ↔ eval ((model p).rep x) q = 0 := by
  have he : (model p).chart 0 x = ((model p).rep x 0)⁻¹ • (model p).rep x := funext fun _ => div_eq_inv_mul _ _
  rw [cons_vec,he,Chow.eval_smul_of_homogeneous hq,mul_eq_zero,
    or_iff_right (pow_ne_zero _ (inv_ne_zero (nonzero p x)))]

theorem exists_equation {S : Set (obj p hp).X} (hS : Chow.DefinedOverAlgebraics (obj p hp).M.chow S)
    (hs : S ≠ univ) : ∃ q : R, q ≠ 0 ∧ ∀ x ∈ S, value (vec p x) q = 0 := by
  obtain ⟨v,hv⟩ := nonempty_compl.mpr hs
  obtain ⟨F,hF,he⟩ := hS
  have hn : ¬ ∀ q ∈ F, eval ((model p).rep v) q = 0 := fun h => hv (he.symm ▸ ⟨mem_univ _,h⟩)
  push Not at hn
  obtain ⟨q,hq,hv'⟩ := hn
  obtain ⟨⟨k,hk⟩,ha⟩ := hF q hq
  obtain ⟨Q,hQ⟩ := Chow.exists_algebraic_lift (I:=Fin (d+1)) ha
  let P := (finSuccEquiv K d Q).eval 1
  have h (x : part p) : value (vec p x) P = 0 ↔ eval ((model p).rep x) q = 0 := by
    rw [←eval_chart hk,←hQ,eval_map]
    change value (vec p x) P = 0 ↔ value (Fin.cons 1 (vec p x)) Q = 0
    rw [value_cons,Polynomial.eval₂_at_one]
  refine ⟨P,fun e => hv' ((h v).mp (by rw [e,map_zero])),fun x hx => (h x).mpr ?_⟩
  exact (he ▸ hx).2 q hq

private theorem exists_nonzero_value {q : R} (h : q ≠ 0) : ∃ v, value v q ≠ 0 := by
  by_contra! hh
  apply h
  apply MvPolynomial.map_injective _ (algebraMap K ℂ).injective
  rw [map_zero]
  exact MvPolynomial.funext fun v => by rw [eval_map,map_zero];exact hh v

theorem persists_of_equation {f : (obj p hp).X → ℂ} {x : (obj p hp).X} (hf : (obj p hp).M.GermAnalytic f x)
    (hx : f x = 0) {q : R} (hq : q ≠ 0) (he : (obj p hp).M.Near x (fun y => f y = 0 → value (vec p y) q = 0)) :
    (obj p hp).M.Near x (fun y => y ∈ (obj p hp).M.arithmeticClosure {x} → f y = 0) := by
  obtain ⟨g,hg,h⟩ := germ_formula (p:=p) hf
  have ht : ∀ᶠ v in 𝓝 (vec p x), g v = 0 → value v q = 0 := by
    filter_upwards [to_vec (h.and he)] with v hv hv'
    obtain ⟨y,rfl,h',he'⟩ := hv
    exact he' (h'.trans hv')
  have hh := persists_of_polynomial hg (h.self.symm.trans hx) (exists_nonzero_value hq) ht
  exact (h.and (of_vec (p:=p) hh)).mono fun _ hu hy => hu.1.trans (hu.2 (specializes_vec (p:=p) hy))

end
end ZilberPink.Coordinates.ScalarIncidence
