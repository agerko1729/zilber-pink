import ZilberPink.ScottLogHorizontal
import ZilberPink.ScottMotionFixed
import ZilberPink.ConjugateMovingBetti

/-! Original and moving conjugated returns intertwine, including at a moved base point. -/

namespace ZilberPink.ScottLog

open Set Filter Function Matrix Coordinates Fuchsian
open PlaneVariation PlaneFlag Infinitesimal AffineLine PathCover
open RiemannCover.Inertia Physical ConjugateReturn LogDegree MeridianLimit
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {A : ℂ → Mat r} {d : Fin r → ℤ} {N : PolMat r}

open Retract ScottMotion Energy.Characters

variable {s : ℕ} {V : Variation (model P) r} {W : Variation (model P) s}
    {B : ℂ → Mat s} (x : punctured P) (C : Realization V A) (D : Realization W B)
    (σ : ArithmeticAut) {y : punctured (P.image σ)} (hy : σ x.val = y.val)

private def turnMatrix (γ : Path y y) :=
  returnMatrix (conjugate σ A) γ (σ.toRingHom.mapMatrix (initial x C))

include hy in
theorem turn_flat (ha : LogarithmicEnds P A) (hb : LogarithmicEnds P B)
    (hA : AnalyticOnNhd ℂ (conjugate σ A) (punctured (P.image σ)))
    (hB : AnalyticOnNhd ℂ (conjugate σ B) (punctured (P.image σ)))
    {K : Space P → Rect s r} (hK : Retract.Flat V W K) (γ : Path y y) :
    returnMatrix (conjugate σ B) γ (σ.toRingHom.mapMatrix (initial x D)) * (K (of x.val x.property)).map σ.toRingHom =
      (K (of x.val x.property)).map σ.toRingHom * returnMatrix (conjugate σ A) γ (σ.toRingHom.mapMatrix (initial x C)) := by
  let z := of x.val x.property
  let F := Retract.gauge C D K
  have h := gauge_horizontal C D K hK
  have hh := horizontal_moving_acted h (Retract.regular h ha hb) σ
  apply Retract.returns hA hB (initial_map_det x C σ) (initial_map_det x D σ) hh _ γ
  have h₀ : F x.val * initial x C = initial x D * K z := by
    change Retract.gauge C D K (coord z) * C.C z (coord z) = D.C z (coord z) * K z
    rw [gauge_coord,Matrix.mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (C.det z)),Matrix.mul_one]
  change acted σ F y.val * (initial x C).map σ.toRingHom = (initial x D).map σ.toRingHom * (K z).map σ.toRingHom
  rw [acted,←hy,σ.symm_apply_apply,←Matrix.map_mul,←Matrix.map_mul,h₀]

private theorem analytic_ad {Ω : Set ℂ} (ha : AnalyticOnNhd ℂ A Ω) : AnalyticOnNhd ℂ (EndHodge.ad ∘ A) Ω := by
  let f : Mat r →ₗ[ℂ] Mat (r*r) := EndHodge.pairLinear.flip 1 - EndHodge.pairLinear 1
  exact fun t ht => (f.toContinuousLinearMap.analyticAt _).comp (ha t ht)

private theorem turn_end (h : NormalSplit P A d) (γ : Path y y) :
    turnMatrix x C.endomorphisms σ γ = EndHodge.action (turnMatrix x C σ γ) := by
  unfold turnMatrix
  have hd : σ.toRingHom.mapMatrix (initial x C.endomorphisms) = EndHodge.action (σ.toRingHom.mapMatrix (initial x C)) :=
    (EndHodge.action_map_hom σ.toRingHom (initial_det x C)).symm
  rw [conjugate_ad,hd,returns_ad (analytic_image h σ) (analytic_ad (analytic_image h σ)) γ (initial_map_det x C σ)]

include hy in
theorem moved_acts (h : NormalSplit P A d) (E : V.MonodromySplit (smooth P) (of x.val x.property))
    {T : ℂ → Mat E.s} {a : Fin E.s → ℤ} (R : Realization E.moving.variation T) (ht : NormalSplit P T a)
    (e : Change ⟨P,x⟩ ⟨P.image σ,y⟩) (g : FundamentalGroup (punctured P) x) :
    E.E.Acts (moved C h σ e g) (moved R ht σ e g) := by
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective (e.loops g).toPath
  change FundamentalGroup.fromPath (.mk γ) = e.loops g at hγ
  let z := of x.val x.property
  let Q := C.based (smooth P) z
  have hi : initial x Q = initial x C := by
    change initial x C * (V.referenceTransport z z).v = _
    rw [V.referenceTransport_self,show (1 : RationalChange r).v = 1 from rfl,mul_one]
  have hu : turnMatrix x Q σ γ = moved C h σ e g := by
    change _ = returnRep (analytic_image h σ) y (initial_map_det x C σ) (e.loops g)
    rw [←hγ,returnRep_loop,turnMatrix,hi]
  have hv : turnMatrix x R σ γ = moved R ht σ e g := by
    change _ = returnRep (analytic_image ht σ) y (initial_map_det x R σ) (e.loops g)
    rw [←hγ,returnRep_loop]
    rfl
  have hh := turn_flat x R Q.endomorphisms σ hy ht.fitted.logarithmicEnds (ends_ad h.fitted.logarithmicEnds)
    (analytic_image ht σ) (by rw [conjugate_ad];exact analytic_ad (analytic_image h σ)) (inclusion E.moving) γ
  change turnMatrix x Q.endomorphisms σ γ * E.E.A.map σ.toRingHom =
    E.E.A.map σ.toRingHom * turnMatrix x R σ γ at hh
  have he : E.E.A.map σ.toRingHom = E.E.A := E.E.rational_A σ.toRingEquiv
  rw [he,turn_end x Q σ h,hu,hv] at hh
  exact acts_of_intertwining _ ((V.rational_algebraicMonodromy z).det_ne (moved_mem C h σ e hy g)) hh

end
end ZilberPink.ScottLog
