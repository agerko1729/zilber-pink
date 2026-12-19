import ZilberPink.CMBoundaryCurve
import ZilberPink.PeriodSquarePullback

/-!
# Closed polynomial conditions on the two modular coordinates
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine

namespace PeriodSquare

open MvPolynomial

private def Ratio (f : Plane → ℂ) : Prop :=
  ∃ p q : Poly, ∀ x, eval (coords x) q ≠ 0 ∧ f x = eval (coords x) p / eval (coords x) q

namespace Ratio
variable {f g : Plane → ℂ}

private theorem const (c : ℂ) : Ratio (fun _ => c) := ⟨C c,1,fun _ => by simp⟩
private theorem add (h : Ratio f) (k : Ratio g) : Ratio (fun x => f x + g x) := by
  obtain ⟨p,q,h⟩ := h
  obtain ⟨u,v,k⟩ := k
  refine ⟨p*v + u*q, q*v,fun x => ?_⟩
  obtain ⟨hn,he⟩ := h x
  obtain ⟨hm,hr⟩ := k x
  simp only [map_mul,map_add,he,hr]
  exact ⟨mul_ne_zero hn hm,by field_simp⟩
private theorem mul (h : Ratio f) (k : Ratio g) : Ratio (fun x => f x * g x) := by
  obtain ⟨p,q,h⟩ := h
  obtain ⟨u,v,k⟩ := k
  refine ⟨p*u,q*v,fun x => ?_⟩
  simp only [map_mul,(h x).2,(k x).2,div_mul_div_comm]
  exact ⟨mul_ne_zero (h x).1 (k x).1,True.intro⟩
private theorem pow (h : Ratio f) (n : ℕ) : Ratio (fun x => f x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul h

private theorem evaluate {A : Type} [CommRing A] (φ : Plane → A →+* ℂ) (h : ∀ a, Ratio (fun z => φ z a))
    (hf : Ratio f) (P : Polynomial A) : Ratio (fun z => P.eval₂ (φ z) (f z)) := by
  induction P using Polynomial.induction_on' with
  | add a b ha hb => simpa only [Polynomial.eval₂_add] using ha.add hb
  | monomial n a => simpa only [Polynomial.eval₂_monomial] using (h a).mul (hf.pow n)

private theorem invariant (i : Fin 2) : Ratio (fun z => jInvariant (coords z i)) := by
  refine ⟨256*(1-X i+X i^2)^3,X i^2*(1-X i)^2,fun z => ?_⟩
  have h : coords z i ≠ 0 ∧ coords z i ≠ 1 := by
    fin_cases i
    · simpa [coords,twice] using coord_notMem z.fst
    simpa [coords,twice] using coord_notMem z.snd
  simp [jInvariant,h.1,sub_ne_zero.mpr h.2.symm]

end Ratio

theorem closed_j_relation (P : AtInfinity.Bivar) (i j : Fin 2) :
    IsClosed {z : Plane | AtInfinity.value P (jInvariant (coords z i)) (jInvariant (coords z j)) = 0} := by
  have hv (a : Polynomial ℂ) : Ratio (fun z => a.eval (jInvariant (coords z j))) :=
    Ratio.evaluate (fun _ => RingHom.id ℂ) Ratio.const (Ratio.invariant j) a
  obtain ⟨p,q,h⟩ := Ratio.evaluate (fun z => Polynomial.evalRingHom (jInvariant (coords z j)))
    hv (Ratio.invariant i) P
  convert closed_zeros p using 1
  ext x
  simp only [mem_setOf_eq,AtInfinity.value,zeros,(h x).2,div_eq_zero_iff,(h x).1,or_false]

end PeriodSquare
end
end ZilberPink.Legendre
