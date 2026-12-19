import ZilberPink.BoxHilbertMove
import ZilberPink.BoxHilbertHeight
import ZilberPink.PacketCurveDegree

/-!
# The field of a marked lift and the height after restoring coordinates
-/

namespace ZilberPink.BoxHilbert

open Polynomial
noncomputable section

open Precision Precision.DiskMoments
open Coordinates Precision.DiskMoments.FieldCover
open Separation (CoeffField)
variable {n q : ℕ} {E : CoeffField}

namespace Box
variable (B : Box E n) (P : PrimeChart.Spec q) (π : Fin n → Fin q)

variable {p : Poly E n} {D : ℕ}
  (C : Choice (B.proj P π) D (Affine.coord E P) p)

theorem marked {v : Vec q} (hv : v ∈ PrimeChart.locus P) (he : v ∘ π = B.stretch C.val) :
    ∃ A : Point E q, C.field ≤ A.field ∧ A.val = v := by
  obtain ⟨u,hu,he'⟩ := B.above_id P π C hv he
  obtain ⟨s,-,hs⟩ := C.fiber.count
  have hh : ∀ σ : ℂ ≃+* ℂ, (∀ a : C.field, σ (a:ℂ) = a) → σ ∘ v ∈ s := by
    intro σ hσ
    rw [← he']
    exact hs _ (Above.aut _ _ hu σ hσ)
  obtain ⟨F,hF,h,hv',-⟩ := LineApprox.LocalPacket.Cluster.Curve.field_of_orbit hh
  exact ⟨⟨F,hF,C.contain.trans h,fun i => ⟨v i,hv' i⟩⟩,h,rfl⟩

variable [NumberField E]

private theorem map_height {F : CoeffField} [NumberField F] (φ : E →+* F) {x : E} {k : ℕ}
    (hx : HeightLE x k) : HeightLE (φ x) k := by
  have he : LineApprox.absoluteHeight x ≤ (k:ℝ) * Real.log 2 :=
    (div_le_iff₀ (Nat.cast_pos.mpr Module.finrank_pos)).mpr (by rw [mul_right_comm]; exact hx)
  rw [← LineApprox.absoluteHeight_map φ x] at he
  unfold HeightLE
  rw [mul_right_comm]
  exact (div_le_iff₀ (Nat.cast_pos.mpr Module.finrank_pos)).mp he

theorem heights {k l : ℕ} (h₁ : ∀ i, HeightLE (B.center i) k) (h₂ : HeightLE B.scalar l)
    (A : Point E q) (hA : C.field ≤ A.field) (hπ : A.val ∘ π = B.stretch C.val) :
    A.heights π (k+l+2) := by
  intro F hF hf j
  letI := hF
  let φ := (IntermediateField.inclusion (A.level.trans hf)).toRingHom
  let ψ := (IntermediateField.inclusion (hA.trans hf)).toRingHom
  let x := ψ (C.φ (MvPolynomial.X j))
  have hx : HeightLE x 1 := Small.height (C.small j)
  have he : A.extend hf (π j) = φ (B.center j) + φ B.scalar * x := by
    apply (algebraMap F ℂ).injective
    rw [map_add,map_mul]
    exact congrFun hπ j
  rw [he]
  exact (map_height φ (h₁ j)).add ((map_height φ h₂).mul hx)

end Box
end
end ZilberPink.BoxHilbert
