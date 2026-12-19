import ZilberPink.CurveCoverAffine
import ZilberPink.CurveCoverOrbit

/-!
# Specialization tests for affine curves finite over a general parameter
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Curve

open Separation Coordinates Polynomial
noncomputable section
open scoped NumberField
open CycloSpecialization (atValue)

variable {n : ℕ} {E : CoeffField} {V : ℂ → Set (Vec n)}

def GenericallyFinite (E : CoeffField) (V : ℂ → Set (Vec n)) : Prop :=
  ∃ p : MvPolynomial (Fin (n+1)) E, ¬ Vanishes V p ∧ ∀ z, ∀ v ∈ V z, value p z v ≠ 0 → (V z).Finite

theorem genericallyFinite_of_finite (h : ∃ z, (V z).Nonempty) (hf : ∀ z, (V z).Finite) :
    GenericallyFinite E V := by
  refine ⟨1,?_,fun z _ _ _ => hf z⟩
  obtain ⟨z,v,hv⟩ := h
  intro he
  simpa using he z v hv

theorem equation_coordinate (i : Fin n) (G : Polynomial (Polynomial E)) :
    ∃ p : MvPolynomial (Fin (n+1)) E, ∀ z v, value p z v = (atValue G z).eval (v i) := by
  let φ : Polynomial E →+* MvPolynomial (Fin (n+1)) E :=
    eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
  refine ⟨G.eval₂ φ (MvPolynomial.X i.succ),fun z v => ?_⟩
  let τ := MvPolynomial.eval₂Hom (algebraMap E ℂ) (Fin.cons z v)
  have he : τ.comp φ = eval₂RingHom (algebraMap E ℂ) z := by ext <;> simp [φ,τ]
  change τ (G.eval₂ φ _) = _
  rw [hom_eval₂,he,atValue,eval_map]
  simp [τ]

theorem AffineOver.presentation_at_generic [NumberField E] (h : AffineOver E V)
    (hf : ∀ z, ∀ v ∈ V z, (∀ p : MvPolynomial (Fin (n+1)) E, value p z v = 0 → Vanishes V p) →
      (V z).Finite) : Nonempty (Presentation E V) := by
  obtain ⟨z,v,hv,hg⟩ := h.generic
  have hf := hf z v hv (fun p => (hg p).mp)
  have hor (i : Fin n) : (values E z (v i)).Finite := by
    refine (hf.image (fun w => w i)).subset ?_
    rintro _ ⟨σ,hσ,hz,rfl⟩
    exact ⟨σ ∘ v,hz ▸ h.stable hv σ hσ,rfl⟩
  choose G hd _ he using fun i => dependent_of_finite (hor i)
  apply h.prime.presentation hd
  intro t x hx i
  obtain ⟨q,hq⟩ := equation_coordinate i (G i)
  have hm : Vanishes V q := (hg q).mp ((hq z v).trans (he i))
  exact (hq t x).symm.trans (hm t x hx)

theorem AffineOver.presentation [NumberField E] (h : AffineOver E V) (hf : GenericallyFinite E V) :
    Nonempty (Presentation E V) := by
  obtain ⟨p,hp,hp'⟩ := hf
  exact h.presentation_at_generic (fun z v hv hg => hp' z v hv (fun hz => hp (hg _ hz)))

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Curve
