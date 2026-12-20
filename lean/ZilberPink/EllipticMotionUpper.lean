import ZilberPink.EllipticMotionLegendre
import ZilberPink.EllipticMotionWitness

/-!
# Upper-half-plane systems admit a relative projective witness
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates Fuchsian OrbitDescent.Jet Matrix AffineLine ModularDescent FilteredLine.LineJet
open scoped MatrixGroups Matrix.Norms.Frobenius
namespace EllipticMotion
variable {P : Finset ℂ} (U : UpperCharts (model P)) {x : ℂ}

open PlaneVariation Fuchsian.EllipticMotion

theorem exists_relative {A : ℂ → Mat 2} {C : Realization U.variation A}
    (h : FlatForm.Adapted C (fun _ => 1)) (hn : ¬ ∃ c, ∀ z, U.jValue z = c) :
    ∃ (x : PathCover.punctured P) (p q : Polynomial ℂ), Nonempty (RelativeWitness A p q x.val) := by
  obtain ⟨x,ha,hd⟩ := exists_algebraic_value U hn
  obtain ⟨m,p,hp⟩ := ModularDescent.rational U hn
  let q := polePolynomial P ^ m
  have hq (z : ℂ) : q.eval z = Fuchsian.poles P z ^ m := by rw [show q = _ from rfl,Polynomial.eval_pow,eval_polePolynomial]
  have he : modularFunction U =ᶠ[𝓝 x.val] ratio p q := by
    filter_upwards [(PathCover.isOpen_punctured P).eventually_mem x.property] with t ht
    rw [ratio,hq,hp _ ht]
  obtain ⟨W,F,hw,hI,h₀,hS,hF,hu⟩ := column_at_value U h x.property ha hd
  have hv : q.eval x.val ≠ 0 := by rw [hq];exact pow_ne_zero _ ((poles_ne_zero _ _).mpr x.property)
  rw [he.deriv_eq] at hd
  rw [he.self_of_nhds] at ha hu
  refine ⟨x,p,q,⟨hv,ha,hd,W,hw,hI,F,h₀,hS,hF,?_⟩⟩
  filter_upwards [hu,he] with t hu he
  rwa [he] at hu
end EllipticMotion
end
end ZilberPink.Legendre
