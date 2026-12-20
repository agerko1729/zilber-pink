import ZilberPink.AdjointMotionUniform
import ZilberPink.ScottLogFlat

/-! At any ordinary point the original and moving ordinary returns can be paired in the splitting marking. -/

namespace ZilberPink.AdjointMotion

open Set Function Matrix Coordinates Module
noncomputable section

open Fuchsian PlaneVariation Infinitesimal AffineLine PathCover ConjugateReturn LogDegree
open Retract ScottMotion Energy.Characters GroupRigidity
open scoped Matrix.Norms.Frobenius

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {z : Space P}

private theorem based_le (V : Variation (model P) r) (z y : Space P) :
    (V.based (smooth P) z).algebraicMonodromy y ⊆ V.algebraicMonodromy z := by
  apply matrixClosure_le _ (V.rational_algebraicMonodromy z)
  rintro _ ⟨γ,rfl⟩
  apply mem_matrixClosure
  rw [Variation.based,(V.originalLattice z).transportChange,Variation.ReferenceLattice.marking,
    show (V.originalLattice z).e = 1 from rfl,one_mul]
  exact V.reference_loop z γ

variable {A : ℂ → Mat r} {d : Fin r → ℤ}
    (D : V.MonodromySplit (smooth P) z) (C : Realization V A) (h : NormalSplit P A d)
    {T : ℂ → Mat D.s} {a : Fin D.s → ℤ} (R : Realization D.moving.variation T) (ht : NormalSplit P T a)
    {x : punctured P} (σ : ArithmeticAut) {y : punctured (P.image σ)}
    (e : Change ⟨P,x⟩ ⟨P.image σ,y⟩) (hy : σ x.val = y.val)

theorem based_trace (g : FundamentalGroup (punctured P) x) :
    (moved (C.based (smooth P) z) h σ e g).trace = (moved C h σ e g).trace :=
  (returnRep_trace (analytic_image h σ) y (initial_map_det x (C.based (smooth P) z) σ) (e.loops g)).trans
    (returnRep_trace (analytic_image h σ) y (initial_map_det x C σ) (e.loops g)).symm

include hy in
theorem moved_paired (g : FundamentalGroup (punctured P) x) :
    Paired D (moved (C.based (smooth P) z) h σ e g) (moved R ht σ e g) := by
  let Q := C.based (smooth P) z
  have hh := based_le V z _ (moved_mem Q h σ e hy g)
  refine ⟨hh,monodromy_preserves_bracket D _ (moved_mem R ht σ e hy g),?_⟩
  apply acts_of_intertwining _ ((V.rational_algebraicMonodromy z).det_ne hh)
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective (e.loops g).toPath
  change FundamentalGroup.fromPath (.mk γ) = e.loops g at hγ
  change EndHodge.action (returnRep (analytic_image h σ) y (initial_map_det x Q σ) (e.loops g)) * D.E.A =
    D.E.A * returnRep (analytic_image ht σ) y (initial_map_det x R σ) (e.loops g)
  rw [←hγ,returnRep_loop,returnRep_loop]
  have hv : AnalyticOnNhd ℂ (EndHodge.ad ∘ conjugate σ A) (punctured (P.image σ)) := by
    let f : Mat r →ₗ[ℂ] Mat (r*r) := EndHodge.pairLinear.flip 1 - EndHodge.pairLinear 1
    exact fun t ht => (f.toContinuousLinearMap.analyticAt _).comp (analytic_image h σ t ht)
  have he := ScottLog.turn_flat x R Q.endomorphisms σ hy ht.fitted.logarithmicEnds (ends_ad h.fitted.logarithmicEnds)
    (analytic_image ht σ) (by rw [conjugate_ad];exact hv) (inclusion D.moving) γ
  have hI : σ.toRingHom.mapMatrix (initial x Q.endomorphisms) =
      EndHodge.action (σ.toRingHom.mapMatrix (initial x Q)) :=
    (EndHodge.action_map_hom σ.toRingHom (initial_det x Q)).symm
  have hD : D.E.A.map σ.toRingHom = D.E.A := D.E.rational_A σ.toRingEquiv
  rw [conjugate_ad,hI,returns_ad (analytic_image h σ) hv γ (initial_map_det x Q σ)] at he
  simpa only [hD] using he

end
end ZilberPink.AdjointMotion
