import ZilberPink.BoxHilbertDegree
import ZilberPink.BoxHilbertTests
import ZilberPink.LocalPacketOrbit

/-!
# Orbit and cardinality bounds for an affine observable
-/

namespace ZilberPink.BoxHilbert

open Polynomial
open CycloSpecialization (CoeffField)
noncomputable section

variable {A R : Type} [CommRing A] [CommRing R] (ρ : A →+* R) (D : ℕ) (x : R)
variable {F : CoeffField} (φ : A →+* F)

def Above (u : R →+* ℂ) : Prop := u.comp ρ = (algebraMap F ℂ).comp φ

theorem Above.aut {u : R →+* ℂ} (hu : Above ρ φ u) (σ : ℂ ≃+* ℂ) (h : ∀ v : F, σ (v:ℂ) = v) :
    Above ρ φ (σ.toRingHom.comp u) := by
  apply RingHom.ext
  intro y
  exact (congrArg σ (DFunLike.congr_fun hu y)).trans (h _)

structure Controlled : Prop where
  count : ∃ s : Finset ℂ, s.card ≤ D ∧ ∀ u, Above ρ φ u → u x ∈ s
  integral : ∀ u, Above ρ φ u → IsIntegral ℚ (u x)
  orbit : ∀ u v, Above ρ φ u → Above ρ φ v →
    ∃ σ : ℂ ≃+* ℂ, (∀ a : F, σ (a:ℂ) = a) ∧ σ (u x) = v x

variable {ρ D x φ} [NumberField F]

theorem Equation.controlled (e : Equation ρ D x) (hd : φ e.d ≠ 0) (hi : Irreducible (e.f.map φ)) :
    Controlled ρ D x φ := by
  classical
  let c := (algebraMap F ℂ) (φ e.d)
  have hc : c ≠ 0 := (_root_.map_ne_zero _).mpr hd
  let p := e.f.map φ
  let q := p.map (algebraMap F ℂ)
  have hp : p.Monic := e.monic.map _
  have hq : q.Monic := hp.map _
  have he (u : R →+* ℂ) (hu : Above ρ φ u) : q.eval (c*u x) = 0 := by
    have h := congrArg u e.zero
    rw [hom_eval₂,map_mul,map_zero,hu,show u (ρ e.d) = c from DFunLike.congr_fun hu _] at h
    change ((e.f.map φ).map (algebraMap F ℂ)).eval (c*u x) = 0
    rwa [Polynomial.map_map,eval_map]
  constructor
  · refine ⟨q.roots.toFinset.image (fun y => y/c),?_,fun u hu => Finset.mem_image.mpr
      ⟨_,Multiset.mem_toFinset.mpr ((mem_roots hq.ne_zero).mpr (he u hu)),mul_div_cancel_left₀ _ hc⟩⟩
    refine Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_))
    exact natDegree_map_le.trans (natDegree_map_le.trans e.degree)
  · intro u hu
    have hv : IsIntegral F (c*u x) := ⟨p,hp,by rw [← eval_map]; exact he u hu⟩
    have h : IsIntegral F (u x) := by
      rw [← inv_mul_cancel_left₀ hc (u x)]
      exact (isIntegral_algebraMap (x:=φ e.d)).inv.mul hv
    exact isIntegral_trans _ h
  intro u v hu hv
  obtain ⟨σ,hσ,h⟩ := Precision.LineApprox.LocalPacket.aut_root hi (he u hu) (he v hv)
  rw [map_mul,show σ c = c from hσ _] at h
  exact ⟨σ,hσ,mul_left_cancel₀ hc h⟩

variable (ρ D) in
theorem control_tests (H : ∀ x, Nonempty (Equation ρ D x)) (s : Finset R) :
    ∃ t : Tests A, ∀ (F : CoeffField) [NumberField F] (φ : A →+* F),
      Solves t φ → ∀ x ∈ s, Controlled ρ D x φ := by
  classical
  let p := fun x => (H x).some
  refine ⟨(s.image (fun x => (p x).d),s.image (fun x => (p x).f)),fun F _ φ h x hx => ?_⟩
  exact (p x).controlled (h.nonzero _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩) (p x).nonzero)
    (h.irreducible _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩) (p x).monic (p x).irr)

end
end ZilberPink.BoxHilbert
