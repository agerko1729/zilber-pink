import ZilberPink.CurveCoverGeneric
import ZilberPink.PacketCurvePrime

/-!
# An open subset of an affine variety irreducible over a number field

The ideal need not remain prime over the
complex numbers. A point generic over the
number field misses every proper closed
subset defined over that field.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Curve

open Separation Coordinates Polynomial
noncomputable section
open scoped NumberField
open CycloSpecialization (atValue)

variable {n : ℕ} {E : CoeffField} {V : ℂ → Set (Vec n)}

def value (p : MvPolynomial (Fin (n+1)) E) (z : ℂ) (v : Vec n) : ℂ :=
  MvPolynomial.eval₂ (algebraMap E ℂ) (Fin.cons z v) p

def AffineOver (E : CoeffField) (V : ℂ → Set (Vec n)) : Prop :=
  ∃ (I : Ideal (MvPolynomial (Fin (n+1)) E)) (U : Set (MvPolynomial (Fin (n+1)) E)),
    I.IsPrime ∧ (∃ z, (V z).Nonempty) ∧
      ∀ z v, v ∈ V z ↔ (∀ p ∈ I, value p z v = 0) ∧ ∃ p ∈ U, value p z v ≠ 0

theorem value_aut (p : MvPolynomial (Fin (n+1)) E) (z : ℂ) (v : Vec n)
    (σ : ℂ ≃+* ℂ) (hσ : ∀ a : E, σ (a:ℂ) = a) : σ (value p z v) = value p (σ z) (σ ∘ v) := by
  unfold value
  induction p using MvPolynomial.induction_on with
  | C c => simpa using hσ c
  | add p q hp hq => simp only [MvPolynomial.eval₂_add,map_add,hp,hq]
  | mul_X p i hp =>
    simp only [MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X,map_mul,hp]
    cases i using Fin.cases <;> simp

theorem AffineOver.stable (h : AffineOver E V) {z : ℂ} {v : Vec n} (hv : v ∈ V z)
    (σ : ℂ ≃+* ℂ) (hσ : ∀ a : E, σ (a:ℂ) = a) : σ ∘ v ∈ V (σ z) := by
  obtain ⟨I,U,_,_,he⟩ := h
  obtain ⟨h,p,hp,hn⟩ := (he z v).mp hv
  refine (he _ _).mpr ⟨fun q hq => ?_,p,hp,?_⟩
  · rw [← value_aut _ _ _ σ hσ,h q hq,map_zero]
  rw [← value_aut _ _ _ σ hσ]
  exact (map_ne_zero σ).mpr hn

theorem AffineOver.generic [NumberField E] (h : AffineOver E V) :
    ∃ z v, v ∈ V z ∧ ∀ p : MvPolynomial (Fin (n+1)) E, value p z v = 0 ↔ Vanishes V p := by
  haveI : Countable E := ((Algebraic.countable ℚ ℂ).mono
    (show (E : Set ℂ) ⊆ {x | IsAlgebraic ℚ x} from fun x hx =>
      IsAlgebraic.algHom E.val (Algebra.IsAlgebraic.isAlgebraic (⟨x,hx⟩:E)))).to_subtype
  obtain ⟨I,U,hI,⟨z,v,hv⟩,he⟩ := h
  obtain ⟨x,hx⟩ := Specialization.exists_point_of_prime E I hI
  have hh (p) : value p (x 0) (Fin.tail x) = 0 ↔ p ∈ I := by simpa [value] using hx p
  have hm : Fin.tail x ∈ V (x 0) := by
    obtain ⟨h,p,hp,hp'⟩ := (he _ _).mp hv
    exact (he _ _).mpr ⟨fun p hp => (hh p).mpr hp,p,hp,fun ht => hp' (h p ((hh p).mp ht))⟩
  exact ⟨x 0,Fin.tail x,hm,fun p => ⟨fun h z v hv => ((he z v).mp hv).1 p ((hh p).mp h),fun h => h _ _ hm⟩⟩

theorem AffineOver.prime [NumberField E] (h : AffineOver E V) : PrimeOver E V := by
  obtain ⟨z,v,hv,hg⟩ := h.generic
  refine ⟨⟨z,v,hv⟩,fun p q h => ?_⟩
  have hh := h z v hv
  rw [MvPolynomial.eval₂_mul,mul_eq_zero] at hh
  exact hh.imp (hg p).mp (hg q).mp

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Curve
