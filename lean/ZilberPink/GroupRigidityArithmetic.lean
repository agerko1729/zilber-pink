import ZilberPink.GroupRigidityTrace
import ZilberPink.GroupRigidityConjugate
import ZilberPink.GroupRigidityFixed
import ZilberPink.RegularSingularConjugate
import ZilberPink.ConjugateMovingOriginal
import ZilberPink.ScottGenerators

/-! An ordinary rank test on the moving Lie representation implies arithmeticity of the original connection. -/

namespace ZilberPink.GroupRigidity

open Set Filter Function Matrix Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open Fuchsian Fuchsian.ConjugateReturn Fuchsian.Infinitesimal AffineLine PathCover
open RiemannCover.Inertia PlaneVariation Fuchsian.Physical

variable {P : Finset ℂ} {x : punctured P} {n : ℕ} (b : MeridianCircuit x n)

theorem pole_of_circuit (i : Fin n) : ∃ q : Pole P, place q = b.place i := by
  have h := mem_range_self (f:=b.place) i
  rw [b.places] at h
  rcases h with h|⟨t,ht,h⟩
  · exact ⟨none,h.symm⟩
  exact ⟨some ⟨t,ht⟩,h⟩

variable {V : Variation (model P) r} {z : Space P} (D : V.MonodromySplit (smooth P) z)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (hx : IsAlgebraic ℚ x.val)

include hx in
theorem algebraic_conjugate_trace {A : ℂ → Mat D.s} (C : Realization D.moving.variation A)
    (ha : LogarithmicEnds P A) (σ : ArithmeticAut)
    (hr : ∑ i, (D.moving.variation.loopMatrices (classicalLine P) x (b.loop i) - 1).rank ≤ 2*D.s)
    (g : FundamentalGroup (punctured P) x) : IsAlgebraic ℚ (conjugateRep x C σ hp ha g).trace := by
  let ρ := conjugateRep x C σ hp ha
  let τ := D.moving.variation.loopMatrices (classicalLine P) x
  have hρ (g) : ρ g ∈ D.E.bracketGroup :=
    monodromy_preserves_bracket D _ (conjugateRep_mem x C σ hp ha hx g)
  have hk (v : Vec D.s) (h : ∀ g, (ρ g).mulVec v = v) : v = 0 := by
    have he := fixed_zero D _ _ (fixed_of_conjugate x C σ hp ha hx v h)
    exact funext fun i => (map_eq_zero σ.symm).mp (congrFun he i)
  have hl (i) : Similar (ρ (b.loop i)) (τ (b.loop i)) := by
    obtain ⟨q,hq⟩ := pole_of_circuit b i
    exact RegularSingular.conjugate_meridian_similar x C σ hp ha hx (hq.symm ▸ b.meridian i)
  apply algebraic_trace D b.circuit ρ hρ hk ?_ ?_ g
  · exact (Finset.sum_le_sum fun i _ => rank_le (hl i)).trans hr
  intro i
  refine ⟨τ (b.loop i),det_ne_zero_of_right_inverse (B:=τ (b.loop i)⁻¹) (by rw [←map_mul,mul_inv_cancel,map_one]),
    ?_,hl i⟩
  obtain ⟨B,hB⟩ := D.moving.variation.loopMatrices_integral (classicalLine P) x (b.loop i)
  intro j k
  change IsAlgebraic ℚ (D.moving.variation.loopMatrices (classicalLine P) x (b.loop i) j k)
  rw [←hB]
  change IsAlgebraic ℚ (B j k : ℂ)
  simpa using isAlgebraic_algebraMap (A:=ℂ) (B j k : ℚ)

include hp hx in
theorem arithmeticConnection
    (hr : ∑ i, (D.moving.variation.loopMatrices (classicalLine P) x (b.loop i) - 1).rank ≤ 2*D.s) :
    ArithmeticConnection V := by
  apply (ArithmeticConnection.iff_moving D hp).mpr
  obtain ⟨A,C,_,ha,_⟩ := D.moving.variation.exists_regular_realization
  obtain ⟨S,_,hs⟩ := exists_generating_loops P x
  apply (iff_algebraic_short hp C ha hs hx).mpr
  intro γ _ σ
  have he := algebraic_conjugate_trace b D hp hx C ha σ hr (.fromPath (.mk γ))
  rwa [conjugateRep,returnRep_loop,return_trace (conjugate_analytic hp C ha σ) (initial_map_det x C σ)] at he

end
end ZilberPink.GroupRigidity
