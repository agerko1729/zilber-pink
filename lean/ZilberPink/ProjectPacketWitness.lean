import ZilberPink.CurveCoverCofinite
import ZilberPink.ProjectPacketRadius

/-!
# A generic test point in either affine chart
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Curve

open Separation Coordinates Polynomial
noncomputable section
open scoped NumberField
open CycloSpecialization (atValue)

open Filter

variable {n : ℕ} {E : CoeffField} {V : ℂ → Set (Vec n)}

def Witness (E : CoeffField) (V : ℂ → Set (Vec n)) : Prop :=
  ∃ z v, z ≠ 0 ∧ (∀ p : MvPolynomial (Fin (n+1)) E, value p z v = 0 ↔ Vanishes V p) ∧
    ∀ i : Fin n, (values E z (v i)).Finite

theorem Witness.presentation (h : Witness E V) : Nonempty (Presentation E V) := by
  obtain ⟨z,v,_,hg,hf⟩ := h
  have hp : PrimeOver E V := by
    constructor
    · by_contra! h
      have he := (hg 1).mpr (fun t x hx => (by simp [h t] at hx : False).elim)
      simp [value] at he
    intro p q h
    have he := (hg _).mpr h
    simp only [value,MvPolynomial.eval₂_mul,mul_eq_zero] at he
    exact he.imp (hg p).mp (hg q).mp
  choose G hd _ he using fun i => dependent_of_finite (hf i)
  apply hp.presentation hd
  intro t x hx i
  obtain ⟨q,hq⟩ := equation_coordinate i (G i)
  exact (hq _ _).symm.trans ((hg q).mp ((hq z v).trans (he i)) _ _ hx)

theorem AffineOver.witness [NumberField E] (h : AffineOver E V)
    (hi : {z | (V z).Nonempty}.Infinite) (hf : ∀ᶠ t in cofinite, (V t).Finite) : Witness E V := by
  obtain ⟨z,v,hv,hg⟩ := h.generic
  have hz := transcendental_of_generic (fun p => (hg p).mp) hi
  refine ⟨z,v,fun h => hz (h.symm ▸ isAlgebraic_zero),hg,fun i => ?_⟩
  refine ((h.finite_at_transcendental hf hz).image (fun w => w i)).subset ?_
  rintro _ ⟨σ,hσ,he,rfl⟩
  exact ⟨σ ∘ v,he ▸ h.stable hv σ hσ,rfl⟩

def turned (t : ℂ) (V : ℂ → Set (Vec n)) (z : ℂ) : Set (Vec n) :=
  {v | z ≠ 0 ∧ v ∈ V (turn t z)}

private theorem polynomial_inv (p : MvPolynomial (Fin (n+1)) E) :
    ∃ (q : MvPolynomial (Fin (n+1)) E) (d : ℕ), ∀ z ≠ 0, ∀ v, value q z v = z^d*value p z⁻¹ v := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨MvPolynomial.C c,0,by simp [value]⟩
  | add p r hp hr =>
    obtain ⟨q,d,hq⟩ := hp
    obtain ⟨s,e,hs⟩ := hr
    refine ⟨MvPolynomial.X 0 ^ e * q + MvPolynomial.X 0 ^ d * s,d+e,fun z hz v => ?_⟩
    unfold value at hq hs ⊢
    simp only [MvPolynomial.eval₂_add,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_pow,MvPolynomial.eval₂_X,
      Fin.cons_zero,hq z hz,hs z hz,pow_add]
    ring
  | mul_X p i hp =>
    obtain ⟨q,d,hq⟩ := hp
    cases i using Fin.cases with
    | zero =>
      refine ⟨q,d+1,fun z hz v => ?_⟩
      rw [hq z hz,pow_succ]
      simp only [value,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X,Fin.cons_zero]
      field_simp
    | succ i =>
      refine ⟨q*MvPolynomial.X i.succ,d,fun z hz v => ?_⟩
      unfold value at hq ⊢
      simp only [MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X,Fin.cons_succ,hq z hz,mul_assoc]

theorem Witness.turned (h : Witness E V) (t : ℂ) : Witness E (turned t V) := by
  obtain ⟨z,v,hz,hg,hf⟩ := h
  have ht (w : ℂ) : turn t w ≠ 0 ↔ w ≠ 0 := by unfold turn; split_ifs <;> simp
  refine ⟨turn t z,v,(ht _).mpr hz,fun p => ?_,fun i => ?_⟩
  · obtain ⟨q,d,hq⟩ : ∃ (q : MvPolynomial (Fin (n+1)) E) (d : ℕ),
        ∀ w ≠ 0, ∀ v, value q w v = w^d*value p (turn t w) v := by
      by_cases h : ‖t‖ ≤ 1
      · exact ⟨p,0,by simp [turn,h]⟩
      simpa only [turn,if_neg h] using polynomial_inv p
    constructor
    · intro hp y x hx
      have h := (hg q).mp (by rw [hq z hz,hp,mul_zero]) (turn t y) x hx.2
      change value q _ _ = 0 at h
      rw [hq _ ((ht _).mpr hx.1),turn_twice,mul_eq_zero] at h
      exact h.resolve_left (pow_ne_zero _ ((ht _).mpr hx.1))
    intro hp
    have hv : Vanishes V (MvPolynomial.X 0 * q) := by
      intro w x hx
      rw [MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X,Fin.cons_zero]
      change w * value q w x = 0
      rcases eq_or_ne w 0 with rfl|hw
      · exact zero_mul _
      have hh := hp (turn t w) x ⟨(ht _).mpr hw,by rwa [turn_twice]⟩
      rw [hq w hw,show value p (turn t w) x = 0 from hh,mul_zero,mul_zero]
    have he := (hg _).mpr hv
    rw [value,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X,Fin.cons_zero,mul_eq_zero] at he
    have he' : value q z v = 0 := he.resolve_left hz
    rw [hq z hz,mul_eq_zero] at he'
    exact he'.resolve_left (pow_ne_zero _ hz)
  refine (hf i).subset ?_
  rintro w ⟨σ,hσ,he,hv⟩
  refine ⟨σ,hσ,?_,hv⟩
  unfold turn at he
  split_ifs at he
  · exact he
  simpa using he

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Curve
