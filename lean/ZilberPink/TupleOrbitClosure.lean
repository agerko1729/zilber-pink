import ZilberPink.HeckeDegreeLocus
import ZilberPink.TubeEnvelopeOpen

/-!
# Every specialization is a classical limit of arithmetic conjugates
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace TupleOrbit
open AffinePrincipal Specialization
variable {n : ℕ} {x y : Vec n}

private theorem cons_one (h : Specialization.Specializes x y) : Specialization.Specializes (Fin.cons 1 x) (Fin.cons 1 y) := by
  apply cons_of_transfer
  intro q hq
  have he (t : Vec n) : q.eval₂ (value t) 1 = value t (q.eval 1) := by
    rw [← map_one (value t),Polynomial.eval₂_at_apply]
  rw [he] at hq ⊢
  exact h _ hq

theorem mem_closure (h : Specialization.Specializes x y) : y ∈ closure {z | ∃ σ : ArithmeticAut, σ ∘ x = z} := by
  let p : PrimeChart.Pol n := 1
  have hp : p ≠ 0 := one_ne_zero
  have ha : PrimeChart.ArithmeticProjection.Algebraic p := by
    intro e
    simp only [p,MvPolynomial.coeff_one]
    split
    · exact isAlgebraic_one
    exact isAlgebraic_zero
  let T := obj p hp
  let s := stable p ha hp
  let u := fun t : Vec n => (⟨t,by simp [region,p]⟩ : region p)
  let b : Vec n → T.X := into p ∘ u
  have hb (t : Vec n) : T.M.chart (0 : Fin (n+1)) (b t) = Fin.cons 1 t := chart_into p (u t)
  let Y := s.envelope (point (b x))
  have hx : b x ∈ (Y : Set T.X) := s.le_envelope _ rfl
  have hy : b y ∈ (Y : Set T.X) := by
    apply (T.M.mem_arithmeticClosure_iff_chart (nonzero p _) (nonzero p _)).mpr
    rw [hb,hb]
    exact cons_one h
  let A := T.M.value ⁻¹' (Y : Set T.X)
  let f : A → Vec n := fun t : A => T.M.chart (0 : Fin (n+1)) (T.M.value t.val) ∘ Fin.succ
  have hf : Continuous f := by
    have hc : Continuous (T.M.chart (0 : Fin (n+1)) ∘ T.M.value) :=
      continuous_iff_continuousAt.mpr fun _ => T.M.continuousAt_chart (nonzero p _)
    exact continuous_pi fun i => (continuous_apply i.succ).comp (hc.comp continuous_subtype_val)
  let a : A := ⟨T.M.point (b y),hy⟩
  have he : f a = y := by
    change T.M.chart (0 : Fin (n+1)) (b y) ∘ Fin.succ = y
    rw [hb]
    exact funext fun _ => Fin.cons_succ _ _ _
  refine mem_closure_iff_nhds.mpr fun U hU => ?_
  obtain ⟨t,ht,σ,hσ⟩ := mem_closure_iff_nhds.mp (s.dense_generic_orbit Y hx Subset.rfl a) _
    (hf.continuousAt (he.symm ▸ hU))
  refine ⟨f t,ht,σ,?_⟩
  change σ ∘ x = T.M.chart (0 : Fin (n+1)) (T.M.value t.val) ∘ Fin.succ
  rw [← hσ,(s.chart_act σ (nonzero p (b x))).2,hb]
  funext i
  simp only [Function.comp_apply,Fin.cons_succ]
end TupleOrbit
end
end ZilberPink.Coordinates
