import ZilberPink.LocalPacketMass

/-!
# Conjugates fixing the complete arithmetic tuple

The representation of the tuple is allowed to
depend on the fixed constants and the projected
value. Only lifts giving the same tuple are used.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket

open Polynomial
noncomputable section
open scoped NumberField

open Separation Coordinates

variable {n : ℕ} {z : ℂ} {p : Polynomial ℂ} {v : Vec n} {H K : ℝ} {E : CoeffField}

def Equivariant (E : CoeffField) (z : ℂ) (g : ℂ → Vec n) : Prop :=
  ∀ σ : ℂ ≃+* ℂ, (∀ a : E, σ (a:ℂ) = a) → σ z = z → ∀ x i, σ (g x i) = g (σ x) i

theorem rational_equivariant (E : CoeffField) (z : ℂ)
    (P Q : Fin n → MvPolynomial (Fin 2) E) :
    Equivariant E z (fun x i => MvPolynomial.eval₂ (algebraMap E ℂ) ![z,x] (P i) /
      MvPolynomial.eval₂ (algebraMap E ℂ) ![z,x] (Q i)) := by
  intro σ he hz x i
  have hh (p : MvPolynomial (Fin 2) E) : σ (MvPolynomial.eval₂ (algebraMap E ℂ) ![z,x] p) =
      MvPolynomial.eval₂ (algebraMap E ℂ) ![z,σ x] p := by
    induction p using MvPolynomial.induction_on with
    | C c => simpa using he c
    | add a b ha hb => simp only [MvPolynomial.eval₂_add,map_add,ha,hb]
    | mul_X a i ha =>
      simp only [MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X,map_mul,ha]
      fin_cases i <;> simp [hz]
  simp only [map_div₀,hh]

def tuplePacket (E F : CoeffField) (v : Vec n) (z x y : ℂ) : Set (F →+* ℂ) :=
  {σ ∈ constantPacket E F z x y | ∀ (a : F) i, (a:ℂ) = v i → σ a = v i}

private theorem tuplePacket_eq {F : CoeffField} [NumberField F] {x y : ℂ} (he : E ≤ F) (hz : z ∈ F) (hx : x ∈ F)
    {g : ℂ → Vec n} (hg : Equivariant E z g) (hx' : g x = v) (hy' : g y = v) :
    tuplePacket E F v z x y = constantPacket E F z x y := by
  ext σ
  refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
  obtain ⟨τ,hτ⟩ := FrameConjugate.exists_extension F σ
  have hE (a : E) : τ (a:ℂ) = a := (hτ ⟨_,he a.property⟩).trans (h.2 _ a.property)
  have hZ : τ z = z := (hτ ⟨_,hz⟩).trans ((h.1 ⟨_,hz⟩).2.1 rfl)
  have hY : τ x = y := (hτ ⟨_,hx⟩).trans ((h.1 ⟨_,hx⟩).2.2 rfl)
  intro a i ha
  calc
    _ = τ (g x i) := by rw [hx',← ha,hτ]
    _ = g (τ x) i := hg τ hE hZ _ _
    _ = _ := by rw [hY,hy']

theorem PacketBound.preserving (h : PacketBound E z H K p) {d b : ℕ} (hb : Locus.ArithmeticCost v d b)
    {g : ℂ → Vec n} (hg : Equivariant E z g) {x : ℂ} (hx : p.eval x = 0) (hx' : g x = v) :
    ∃ (J : CoeffField) (_ : NumberField J), E ≤ J ∧ Complex.I ∈ J ∧ z ∈ J ∧ x ∈ J ∧ (∀ i, v i ∈ J) ∧
      ∀ (F : CoeffField) [NumberField F], J ≤ F → ∀ y, p.eval y = 0 → g y = v →
        0 < mass (tuplePacket E F v z x y) ∧ H ≤ p.natDegree * K * mass (tuplePacket E F v z x y) := by
  obtain ⟨J,hJ,_,hj,_⟩ := hb
  letI := hJ
  obtain ⟨S,_,_,he,hh⟩ := h
  obtain ⟨T,hT,ht,hi,hz,hy,hh⟩ := hh x ((he x).mpr hx)
  letI := hT
  let U := T ⊔ J
  haveI : NumberField U := NumberField.of_module_finite ℚ U
  have h₁ : T ≤ U := le_sup_left
  have h₂ : J ≤ U := le_sup_right
  refine ⟨U,inferInstance,ht.trans h₁,h₁ hi,h₁ hz,h₁ hy,fun i => h₂ (hj i),?_⟩
  intro F hF hf y hy' hy''
  have hTF := h₁.trans hf
  rw [tuplePacket_eq (ht.trans hTF) (hTF hz) (hTF hy) hg hx' hy'']
  exact hh F hTF y ((he y).mpr hy')

end
end ZilberPink.Precision.LineApprox.LocalPacket
