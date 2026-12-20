import ZilberPink.EllipticDyadicCritical
import ZilberPink.EllipticMotionPositive
import ZilberPink.LegendrePeriod

/-! Arithmetic modular invariants supply rational coordinates both generally and for the Legendre atlas. -/

namespace ZilberPink.EllipticDyadic

open PathCover Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover Coordinates Fuchsian PlaneVariation AffineLine Legendre Legendre.ModularDescent

variable {P : Finset ℂ} (U : UpperCharts (model P))

theorem exists_chart (hp : ∀ z ∈ P, IsAlgebraic ℚ z) (hn : ¬ ∃ c, ∀ z, U.jValue z = c) :
    ∃ D : Chart P, ∀ t ∉ P, modularFunction U t = D.J.val t := by
  obtain ⟨n,p,ha,he⟩ := arithmetic_j U hp hn
  let b := polePolynomial P ^ n
  have hb (z) : b.eval z = Fuchsian.poles P z ^ n := by
    rw [show b = _ from rfl,Polynomial.eval_pow,eval_polePolynomial]
  let F : PlaneFunction P ∅ := ⟨p,b,fun z hz => by
    rw [hb];exact pow_ne_zero _ ((poles_ne_zero _ _).mpr hz),fun _ _ => Finset.notMem_empty _⟩
  have hf : F.Algebraic := by
    refine ⟨ha,algebraic_coefficients_of_equivariant hp fun σ t _ => ?_⟩
    change b.eval (σ t) = σ (b.eval t)
    rw [hb,hb,map_pow,arithmetic_poles hp]
  have hu (t) (ht : t ∉ P) : modularFunction U t = F.val t := by
    change _ = p.eval t / b.eval t
    rw [hb,he _ ht]
  obtain ⟨x,_,hd⟩ := exists_ordinary U hn
  have h : modularFunction U =ᶠ[𝓝 x.val] F.val :=
    ((isOpen_punctured P).eventually_mem x.property).mono hu
  rw [h.deriv_eq] at hd
  exact ⟨⟨hp,F,hf,x.val,x.property,hd⟩,hu⟩

theorem usual_coord {x : ℂ} (hx : x ∉ twice) : usual.f (PlaneVariation.line twice x) = x := by
  change coord (PlaneVariation.line twice x) - 0 = x
  rw [coord_line hx,sub_zero]

theorem usual_value {x y : ℂ} (hx : x ∉ twice) (hy : y ∉ twice) :
    usual.charts.value (PlaneVariation.line twice x) (PlaneVariation.line twice y) =
      (Patch.pick x).value y := by
  change (Patch.pick (usual.f _)).value (usual.f _) = _
  rw [usual_coord hx,usual_coord hy]

theorem usual_function {x : ℂ} (hx : x ∉ twice) : modularFunction usual.charts x = jInvariant x := by
  have h := Delta.J_patch (usual.sheet (PlaneVariation.line twice x))
    (usual.charts.covers (PlaneVariation.line twice x))
  exact h.trans (congrArg jInvariant (usual_coord hx))

theorem legendre_chart : ∃ C : Chart twice, ∀ t ∉ twice, C.J.val t = jInvariant t := by
  have hp : ∀ t ∈ twice, IsAlgebraic ℚ t := by
    simp [twice]
    exact ⟨isAlgebraic_zero,isAlgebraic_one⟩
  have hv : 0 < usual.charts.variation.data.p (whole (Space twice)) := by
    change 0 < usual.variation.data.p _
    rw [usual_period]; norm_num
  obtain ⟨C,hC⟩ := exists_chart usual.charts hp (nonconstant hv)
  exact ⟨C,fun t ht => (hC t ht).symm.trans (usual_function ht)⟩

end
end ZilberPink.EllipticDyadic
