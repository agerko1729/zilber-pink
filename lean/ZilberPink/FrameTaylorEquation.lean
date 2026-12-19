import ZilberPink.ArithmeticFrameFunctions
import Mathlib.Algebra.Polynomial.Derivative

namespace ZilberPink.FrameTaylor

open Set Function Filter
open scoped Topology
noncomputable section


open Polynomial
open ArithmeticFrame (K inc)

abbrev Biv := Polynomial (Polynomial K)
def place (t z : ℂ) : Biv →+* ℂ := eval₂RingHom (eval₂RingHom inc t) z
def translate (a b : K) : Biv →+* Biv :=
  eval₂RingHom (C.comp (eval₂RingHom C (C a + X))) (C (C b) + X)

theorem place_translate (a b : K) (t z : ℂ) (p : Biv) :
    place t z (translate a b p) = place (inc a + t) (inc b + z) p := by
  have he : (place t z).comp (translate a b) = place (inc a+t) (inc b+z) := by
    ext <;> simp [translate,place]
  exact DFunLike.congr_fun he p

private theorem split {R : Type} [CommRing R] (p : Polynomial R) (x : R) :
    ∃ q, p = C (p.eval x) + (X-C x) * q ∧ q.eval x = p.derivative.eval x := by
  obtain ⟨q,hq⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := x)
  have he : p = C (p.eval x) + (X-C x) * q := by rw [← hq];ring
  refine ⟨q,he,?_⟩
  rw [he]
  simp [derivative_mul]

/-- Taylor expansion in two variables with only the constant and
the second-variable linear term singled out. -/
theorem expansion (p : Biv) (a b : K) :
    ∃ (d : K) (P R : Biv), inc d = place (inc a) (inc b) p.derivative ∧
      ∀ t z, place (inc a+t) (inc b+z) p =
        place (inc a) (inc b) p + inc d * z + t * place t z P + z^2 * place t z R := by
  obtain ⟨q,hq,hd⟩ := split p (C b)
  obtain ⟨r,hr,_⟩ := split q (C b)
  let u := p.eval (C b)
  let v := q.eval (C b)
  obtain ⟨U,hU,_⟩ := split u a
  obtain ⟨V,hV,_⟩ := split v a
  have hm (s : Biv) : inc ((s.eval (C b)).eval a) = place (inc a) (inc b) s := by
    have he : (inc.comp (evalRingHom a)).comp (evalRingHom (C b)) = place (inc a) (inc b) := by
      ext <;> simp [place]
    exact DFunLike.congr_fun he s
  refine ⟨v.eval a,translate a b (C U + (X-C (C b))*C V),translate a b r,?_,fun t z => ?_⟩
  · rw [show v = p.derivative.eval (C b) from hd,hm]
  rw [place_translate,place_translate,← hm]
  have he : p = C (C (u.eval a) + (X-C a)*U) +
      (X-C (C b)) * (C (C (v.eval a) + (X-C a)*V) + (X-C (C b))*r) := by
    rw [← hU,← hV,← hr,← hq]
  change _ = inc (u.eval a) + _ + _ + _
  conv_lhs => rw [he]
  simp [place]
  ring

/-- The translated simple-root equation has a fixed point form
whose derivative in the unknown vanishes at the origin. -/
theorem equation (p : Biv) (a b : K) (hp : place (inc a) (inc b) p = 0)
    (hd : place (inc a) (inc b) p.derivative ≠ 0) :
    ∃ P R : Biv, ∀ t z, place (inc a+t) (inc b+z) p = 0 →
      z = t * place t z P + z^2 * place t z R := by
  obtain ⟨d,P,R,he,hu⟩ := expansion p a b
  have hn : inc d ≠ 0 := he.trans_ne hd
  let c : Biv := C (C (-(d⁻¹)))
  refine ⟨c*P,c*R,fun t z hz => ?_⟩
  rw [hu,hp,zero_add] at hz
  have hc : place t z c = -(inc d)⁻¹ := by simp [place,c]
  rw [map_mul,map_mul,hc]
  field_simp
  linear_combination hz

end
end ZilberPink.FrameTaylor
