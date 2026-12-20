import ZilberPink.LineJetState
import ZilberPink.GaugeRegularOps
import ZilberPink.LegendreGermPair
import ZilberPink.ModularDescentProjective

/-!
# An arithmetic Taylor witness for a nonconstant projective solution
-/

namespace ZilberPink.Fuchsian

open Coordinates Infinitesimal FilteredLine LineJet OrbitDescent.Jet Matrix Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {A : ℂ → Mat 2} {x : ℂ}

structure ProjectiveWitness (A : ℂ → Mat 2) (x : ℂ) where
  U : ℂ → Mat 2
  linear : ∀ᶠ t in 𝓝 x, LinearAt A U t
  invertible : (U x).det ≠ 0
  F : ℂ → Mat 2
  initial : F 0 = 1
  moving : deriv (fun t => F t 1 0) 0 ≠ 0
  rationalJets : ∀ (σ : ArithmeticAut) i j, GermPair σ (fun t => F t i j) (fun t => F t i j)
  upper : ∀ᶠ t in 𝓝 0, (U (x+t) * F t) 1 0 = 0

namespace ProjectiveWitness

variable (H : ProjectiveWitness A x)

private theorem plus {σ : ArithmeticAut} {f g u v : ℂ → ℂ} (h : GermPair σ f g) (k : GermPair σ u v) :
    GermPair σ (fun t => f t + u t) (fun t => g t + v t) := by
  refine ⟨h.left.add k.left,h.right.add k.right,fun n => ?_⟩
  rw [iteratedDeriv_fun_add h.left.contDiffAt k.left.contDiffAt,
    iteratedDeriv_fun_add h.right.contDiffAt k.right.contDiffAt,map_add,h.derivatives,k.derivatives]

private theorem product {σ : ArithmeticAut} {B C D E : ℂ → Mat 2}
    (h : ∀ i j, GermPair σ (fun t => B t i j) (fun t => C t i j))
    (k : ∀ i j, GermPair σ (fun t => D t i j) (fun t => E t i j)) (i j : Fin 2) :
    GermPair σ (fun t => (B t * D t) i j) (fun t => (C t * E t) i j) := by
  simp only [mul_apply,Fin.sum_univ_two]
  exact plus ((h i 0).mul (k 0 j)) ((h i 1).mul (k 1 j))

theorem conjugate_solution (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (ha : Regular P A)
    (hx : x ∉ P) (hq : IsAlgebraic ℚ x) (σ : ArithmeticAut) :
    ∃ V : ℂ → Mat 2, (∀ᶠ t in 𝓝 x, LinearAt (conjugate σ A) V t) ∧ (V x).det ≠ 0 ∧
      ∀ᶠ t in 𝓝 0, (V (x+t) * H.F t) 1 0 = 0 := by
  let D : FilteredLine.Data 2 := fun _ => A
  have hD : RationalInParameter P D := fun _ => ha
  obtain ⟨F⟩ := exists_flow hD hx
  have hA : RationalInParameter P (act D σ) := fun _ => ha.conjugated hp σ
  obtain ⟨G⟩ := exists_flow hA hx
  let L := H.U x
  let K := σ.toRingHom.mapMatrix L
  have hF : ∀ᶠ t in 𝓝 x, LinearAt A (fun t => F.U t * L) t :=
    F.equation.mono fun t ht => (ht.2.mul_const L).congr_deriv (mul_assoc ..)
  have hG : ∀ᶠ t in 𝓝 x, LinearAt (conjugate σ A) (fun t => G.U t * K) t :=
    G.equation.mono fun t ht => (ht.2.mul_const K).congr_deriv (mul_assoc ..)
  have he : (fun t => F.U t * L) =ᶠ[𝓝 x] H.U :=
    linear_eq_germ (hD.analytic none hx) hF H.linear (by simp only [F.initial,one_mul,L])
  refine ⟨fun t => G.U t * K,hG,?_,?_⟩
  · simp only [G.initial,one_mul,K,← RingHom.map_det]
    exact (map_ne_zero σ).mpr H.invertible
  have hh := F.ode σ G hD hp hx hq
  have hK (i j) : GermPair σ (fun _ => L i j) (fun _ => K i j) := GermPair.const σ _
  have hu := product (B:=F.direct) (C:=G.direct) (D:=fun _ => L) (E:=fun _ => K)
    (fun i j => (F.direct_pair G σ i j).germPair hh) hK
  apply (product (B:=fun t => F.direct t * L) (C:=fun t => G.direct t * K) (D:=H.F) (E:=H.F)
    hu (H.rationalJets σ) 1 0).zero_iff.mp
  filter_upwards [(translate x).eventually he,H.upper] with t a b
  change (F.U (x+t) * L * H.F t) 1 0 = 0
  rw [a,b]

end ProjectiveWitness
end
end ZilberPink.Fuchsian
