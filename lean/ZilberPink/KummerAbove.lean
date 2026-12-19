import ZilberPink.KummerPackets
import ZilberPink.FrameConjugateEmbeddings

/-!
# Embedding packets preserving the entire point

Two lifts of a projected value can be required
to represent the same entire tuple. We allow
any representation equivariant under field
automorphisms fixing the Gaussian unit.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

open Separation Coordinates

variable {n : ℕ} {z : ℂ} {v : Vec n} {H K : ℝ}

def Equivariant (g : ℂ → Vec n) : Prop :=
  ∀ σ : ℂ ≃+* ℂ, σ Complex.I = Complex.I → ∀ x i, σ (g x i) = g (σ x) i

def fullPacket (F : CoeffField) (v : Vec n) (z x y : ℂ) : Set (F →+* ℂ) :=
  {σ ∈ packets F z x y | ∀ (a : F) i, (a:ℂ) = v i → σ a = v i}

private theorem fullPacket_eq {F : CoeffField} [NumberField F] {x y : ℂ} (hi : Complex.I ∈ F) (hx : x ∈ F)
    {g : ℂ → Vec n} (hg : Equivariant g) (hx' : g x = v) (hy' : g y = v) :
    fullPacket F v z x y = packets F z x y := by
  ext σ
  refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
  obtain ⟨τ,hτ⟩ := FrameConjugate.exists_extension F σ
  have hI : τ Complex.I = Complex.I := (hτ ⟨_,hi⟩).trans ((h ⟨_,hi⟩).1 rfl)
  have hY : τ x = y := (hτ ⟨_,hx⟩).trans ((h ⟨_,hx⟩).2.2 rfl)
  intro a i ha
  calc
    _ = τ (g x i) := by rw [hx',← ha,hτ]
    _ = g (τ x) i := hg τ hI _ _
    _ = _ := by rw [hY,hy']

def FullPackets (v : Vec n) (z : ℂ) (H K : ℝ) : Prop :=
  ∀ (p : Polynomial ℤ) (g : ℂ → Vec n), ramified p → Equivariant g →
    ∀ x : ℂ, (poly p).eval x = z → g x = v →
      ∃ (E : CoeffField) (_ : NumberField E), Complex.I ∈ E ∧ z ∈ E ∧ x ∈ E ∧ (∀ i, v i ∈ E) ∧
        ∀ (F : CoeffField) [NumberField F], E ≤ F → ∀ y, (poly p).eval y = z → g y = v →
          0 < mass (fullPacket F v z x y) ∧ H ≤ p.natDegree * K * mass (fullPacket F v z x y)

theorem Simultaneous.fullPackets (h : Simultaneous z H K) {d b : ℕ} (hb : Locus.ArithmeticCost v d b) :
    FullPackets v z H K := by
  obtain ⟨J,hJ,_,hj,_⟩ := hb
  letI := hJ
  intro p g hp hg x hx hx'
  obtain ⟨S,_,_,he,hh⟩ := h p hp
  obtain ⟨E,hE,hi,hz,hy,hh⟩ := hh x ((he x).mpr hx)
  letI := hE
  let E' := E ⊔ J
  haveI : NumberField E' := NumberField.of_module_finite ℚ E'
  have h₁ : E ≤ E' := le_sup_left
  have h₂ : J ≤ E' := le_sup_right
  refine ⟨E',inferInstance,h₁ hi,h₁ hz,h₁ hy,fun i => h₂ (hj i),?_⟩
  intro F hF hf y hy' hy''
  have hEF := h₁.trans hf
  rw [fullPacket_eq (hEF hi) (hEF hy) hg hx' hy'']
  exact hh F hEF y ((he y).mpr hy')

theorem Simultaneous.rescale (h : Simultaneous z H K) {H' K' B : ℝ}
    (hB : 0 ≤ B) (hh : H' ≤ B*H) (hk : B*K ≤ K') : Simultaneous z H' K' := by
  intro p hp
  obtain ⟨S,hs,hc,he,h'⟩ := h p hp
  refine ⟨S,hs,hc,he,fun x hx => ?_⟩
  obtain ⟨E,hE,hI,hz,hx,h'⟩ := h' x hx
  refine ⟨E,hE,hI,hz,hx,fun F hF hf y hy => ?_⟩
  obtain ⟨hm,ht⟩ := h' F hf y hy
  refine ⟨hm,?_⟩
  calc
    _ ≤ B*(p.natDegree*K*mass (packets F z x y)) := hh.trans (mul_le_mul_of_nonneg_left ht hB)
    _ = p.natDegree*(B*K)*mass (packets F z x y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)) hm.le

end
end ZilberPink.Precision.LineApprox
