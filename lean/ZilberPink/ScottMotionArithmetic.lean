import ZilberPink.ScottMotionFixed
import ZilberPink.ScottRigid

/-! Both the physical rigidity test and the Lie criterion apply with moving complex punctures. -/

namespace ZilberPink.ScottMotion

open Set Filter Function Matrix Coordinates Fuchsian
open PlaneVariation PlaneFlag Infinitesimal AffineLine PathCover
open RiemannCover.Inertia Physical ConjugateReturn LogDegree MeridianLimit
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {A : ℂ → Mat r} {d : Fin r → ℤ} {N : PolMat r}

open Energy.Characters GroupRigidity

variable {V : Variation (model P) r} {x : punctured P}
    (C : Realization V A) (h : NormalSplit P A d) {n : ℕ} (b : MeridianCircuit x n)

def AlgebraicMotion (x : punctured P) : Prop :=
  ∀ (σ : ArithmeticAut) (y : punctured (P.image σ)) (e : Change ⟨P,x⟩ ⟨P.image σ,y⟩),
    σ x.val = y.val → MeridianOrbit.Slide e → (∀ t ∈ P, e.map t = σ t) →
    ∀ g, IsAlgebraic ℚ (moved C h σ e g).trace

theorem scalar_criterion (hi : Scott.Irreducible (V.loopMatrices (classicalLine P) x))
    (hr : ∑ i, Scott.codim (V.loopMatrices (classicalLine P) x (b.loop i)) < 2*(r*r)) :
    AlgebraicMotion C h x := by
  intro σ y e _ he hm g
  have hs (i) := (paired C h σ b e he hm i).symm
  obtain ⟨T,hT,ht⟩ := b.circuit.similar (τ := moved C h σ e) hi hr (fun i => by
    obtain ⟨T,hT,ht⟩ := hs i
    exact ⟨T,(isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hT),ht⟩)
  rw [Scott.trace_eq_of_similar hT (ht g)]
  obtain ⟨B,hB⟩ := V.loopMatrices_integral (classicalLine P) x g
  rw [←hB,←AddMonoidHom.map_trace]
  change IsAlgebraic ℚ (B.trace:ℂ)
  simpa using isAlgebraic_algebraMap (A:=ℂ) (B.trace:ℚ)

variable {z : Space P} (D : V.MonodromySplit (smooth P) z)
    {B : ℂ → Mat D.s} (R : Realization D.moving.variation B) {a : Fin D.s → ℤ} (hn : NormalSplit P B a)

theorem group_criterion
    (hr : ∑ i, (D.moving.variation.loopMatrices (classicalLine P) x (b.loop i)-1).rank ≤ 2*D.s) :
    AlgebraicMotion R hn x := by
  intro σ y e hy he hm g
  let ρ := moved R hn σ e
  let τ := D.moving.variation.loopMatrices (classicalLine P) x
  have hρ (g) : ρ g ∈ D.E.bracketGroup := monodromy_preserves_bracket D _ (moved_mem R hn σ e hy g)
  have hk (v : Vec D.s) (h : ∀ g, (ρ g).mulVec v = v) : v = 0 := by
    have hh := fixed_zero D _ _ (moved_fixed R hn σ e hy v h)
    exact funext fun i => (map_eq_zero σ.symm).mp (congrFun hh i)
  have hl (i) : Similar (ρ (b.loop i)) (τ (b.loop i)) := paired R hn σ b e he hm i
  apply algebraic_trace D b.circuit ρ hρ hk ?_ ?_ g
  · exact (Finset.sum_le_sum fun i _ => rank_le (hl i)).trans hr
  intro i
  refine ⟨τ (b.loop i),det_ne_zero_of_right_inverse (B:=τ (b.loop i)⁻¹) (by rw [←map_mul,mul_inv_cancel,map_one]),
    ?_,hl i⟩
  obtain ⟨T,hT⟩ := D.moving.variation.loopMatrices_integral (classicalLine P) x (b.loop i)
  intro j k
  change IsAlgebraic ℚ (D.moving.variation.loopMatrices (classicalLine P) x (b.loop i) j k)
  rw [←hT]
  change IsAlgebraic ℚ (T j k : ℂ)
  simpa using isAlgebraic_algebraMap (A:=ℂ) (T j k : ℚ)

end
end ZilberPink.ScottMotion
