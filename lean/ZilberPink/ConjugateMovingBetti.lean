import ZilberPink.ConjugateMovingEnd
import ZilberPink.ConjugateClosureReturn

/-!
# Conjugated return maps respect flat comparisons in Betti coordinates
-/

namespace ZilberPink.Fuchsian.ConjugateReturn

open Matrix Filter Coordinates Infinitesimal AffineLine PathCover Retract
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r s : ℕ} {P : Finset ℂ} {V : Variation (model P) r} {W : Variation (model P) s}
    {A : ℂ → Mat r} {B : ℂ → Mat s} (x : punctured P) (C : Realization V A)
    (D : Realization W B) (σ : ArithmeticAut) (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (ha : LogarithmicEnds P A) (hb : LogarithmicEnds P B) (hx : IsAlgebraic ℚ x.val)

def loop (γ : Path x x) := returnMatrix (conjugate σ A) γ (σ.toRingHom.mapMatrix (initial x C))

include hp ha hx in
theorem loop_det (γ : Path x x) : (loop x C σ γ).det ≠ 0 :=
  (V.rational_algebraicMonodromy _).det_ne (return_mem_monodromy x C σ hp ha hx γ)

include hp ha hb hx in
theorem loop_flat {K : Space P → Rect s r} (hK : Retract.Flat V W K) (γ : Path x x) :
    loop x D σ γ * (K (of x.val x.property)).map σ.toRingHom =
      (K (of x.val x.property)).map σ.toRingHom * loop x C σ γ := by
  let z := of x.val x.property
  let F := Retract.gauge C D K
  have h := gauge_horizontal C D K hK
  have hh := horizontal_acted h (Retract.regular h ha hb) hp σ
  apply Retract.returns (conjugate_analytic hp C ha σ) (conjugate_analytic hp D hb σ)
    (initial_map_det x C σ) (initial_map_det x D σ) hh _ γ
  have h₀ : F x.val * initial x C = initial x D * K z := by
    change Retract.gauge C D K (coord z) * C.C z (coord z) = D.C z (coord z) * K z
    rw [gauge_coord,Matrix.mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (C.det z)),Matrix.mul_one]
  change acted σ F x.val * (initial x C).map σ.toRingHom = (initial x D).map σ.toRingHom * (K z).map σ.toRingHom
  rw [acted,ArithmeticAut.fix σ.symm hx,← Matrix.map_mul,← Matrix.map_mul,h₀]

include hp ha in
theorem loop_end (γ : Path x x) :
    loop x C.endomorphisms σ γ = EndHodge.action (loop x C σ γ) := by
  have h := conjugate_analytic hp C.endomorphisms (ends_ad ha) σ
  rw [conjugate_ad] at h
  unfold loop
  have hd : σ.toRingHom.mapMatrix (initial x C.endomorphisms) = EndHodge.action (σ.toRingHom.mapMatrix (initial x C)) :=
    (EndHodge.action_map_hom σ.toRingHom (initial_det x C)).symm
  rw [conjugate_ad,hd,returns_ad (conjugate_analytic hp C ha σ) h γ (initial_map_det x C σ)]

include hp ha hx in
theorem loop_acts {z : Space P} (E : V.MonodromySplit (smooth P) z)
    {T : ℂ → Mat E.s} (R : Realization E.moving.variation T) (ht : LogarithmicEnds P T) (γ : Path x x) :
    E.E.Acts (loop x (C.based (smooth P) z) σ γ) (loop x R σ γ) := by
  let Q := C.based (smooth P) z
  have h := loop_flat x R Q.endomorphisms σ hp ht (ends_ad ha) hx (inclusion E.moving) γ
  change loop x Q.endomorphisms σ γ * E.E.A.map σ.toRingHom = E.E.A.map σ.toRingHom * loop x R σ γ at h
  have he : E.E.A.map σ.toRingHom = E.E.A := E.E.rational_A σ.toRingEquiv
  rw [he,loop_end x Q σ hp ha] at h
  exact acts_of_intertwining _ (loop_det x Q σ hp ha hx γ) h

end
end ZilberPink.Fuchsian.ConjugateReturn
