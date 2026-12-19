import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import ZilberPink.AffineDensity
import ZilberPink.PrimeChartHeight

/-!
# Local dimension of a prime affine locus at a closed point
-/

namespace ZilberPink.PrimeChart

open Coordinates MvPolynomial
noncomputable section

variable {n : ℕ}

def evalPrime (x : Vec n) : Spec n := ⟨RingHom.ker (eval x),RingHom.ker_isPrime _⟩

theorem height_evalPrime (x : Vec n) : Order.height (evalPrime x) = n := by
  apply le_antisymm ((le_self_add).trans (height_add_coheight_le _))
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    have he : tail (evalPrime x) = evalPrime (Fin.tail x) := by
      apply PrimeSpectrum.ext
      ext p
      change eval x ((finSuccEquiv ℂ n).symm (Polynomial.C p)) = 0 ↔ _
      rw [← Fin.cons_self_tail x,eval_cons,Polynomial.eval₂_C,Fin.tail_cons]
      rfl
    let q := Polynomial.X - Polynomial.C (C (x 0) : Pol n)
    have hq : (finSuccEquiv ℂ n).symm q ∈ (evalPrime x).asIdeal := by
      change eval x _ = 0
      rw [← Fin.cons_self_tail x,eval_cons]
      simp [q]
    have hk : q.leadingCoeff ∉ (tail (evalPrime x)).asIdeal := by
      rw [he,show q.leadingCoeff = 1 from Polynomial.monic_X_sub_C _]
      change eval _ 1 ≠ 0
      simp
    have hd := height_tail_add_one_le (evalPrime x) ⟨q,hq,hk⟩
    rw [he] at hd
    simpa only [Nat.cast_succ] using (add_le_add_left (ih (Fin.tail x)) 1).trans hd

theorem coord_krullDim (P : Spec n) : ringKrullDim (Coord P) = (Order.coheight P : WithBot ℕ∞) := by
  change ringKrullDim (Pol n ⧸ P.asIdeal) = _
  rw [ringKrullDim_quotient,Order.coheight_eq_krullDim_Ici]
  rfl

def character (P : Spec n) {x : Vec n} (hx : x ∈ locus P) : Coord P →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ P.asIdeal (aeval x) hx

def pointIdeal (P : Spec n) {x : Vec n} (hx : x ∈ locus P) : Ideal (Coord P) :=
  RingHom.ker (character P hx).toRingHom

instance (P : Spec n) {x : Vec n} (hx : x ∈ locus P) : (pointIdeal P hx).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (fun z => ⟨algebraMap ℂ (Coord P) z,(character P hx).commutes z⟩)

abbrev Local (P : Spec n) {x : Vec n} (hx : x ∈ locus P) := Localization.AtPrime (pointIdeal P hx)

private theorem normalization_bounds (P : Spec n) {x : Vec n} (hx : x ∈ locus P) :
    ∃ (d : ℕ) (f : Pol d →ₐ[ℂ] Coord P), Function.Injective f ∧ f.IsIntegral ∧
      ringKrullDim (Coord P) ≤ d ∧ (d : WithBot ℕ∞) ≤ ringKrullDim (Local P hx) := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (pointIdeal P hx) (Local P hx)]
  obtain ⟨d,_,f,hi,hint⟩ := exists_integral_inj_algHom_of_quotient P.asIdeal P.isPrime.ne_top
  algebraize [f.toRingHom]
  letI : FaithfulSMul (Pol d) (Coord P) := (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  letI : Algebra.IsIntegral (Pol d) (Coord P) := ⟨hint⟩
  have hu : ringKrullDim (Coord P) ≤ ringKrullDim (Pol d) :=
    Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap (Pol d) (Coord P)))
      (fun _ _ h => Ideal.IsIntegral.comap_lt_comap h)
  have hd : ringKrullDim (Pol d) = (↑(d:ℕ∞) : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field,Nat.card_fin,zero_add]
    rfl
  let g := (character P hx).comp f
  let y := g ∘ MvPolynomial.X
  let I := pointIdeal P hx
  have he : I.under (Pol d) = (evalPrime y).asIdeal := by
    ext p
    change g p = 0 ↔ (aeval y) p = 0
    rw [← MvPolynomial.aeval_unique g]
  have hb : (I.under (Pol d)).height ≤ I.height := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (I.under (Pol d)) I]
    exact le_self_add
  rw [he,PrimeSpectrum.height_eq_orderHeight,height_evalPrime] at hb
  exact ⟨d,f,hi,hint,hu.trans_eq hd,WithBot.coe_le_coe.mpr hb⟩

theorem local_krullDim (P : Spec n) {x : Vec n} (hx : x ∈ locus P) :
    ringKrullDim (Local P hx) = ringKrullDim (Coord P) := by
  obtain ⟨d,_,_,_,h,h'⟩ := normalization_bounds P hx
  refine le_antisymm ?_ (h.trans h')
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (pointIdeal P hx) (Local P hx)]
  exact Ideal.height_le_ringKrullDim_of_isPrime

theorem exists_normalization_of_dim (P : Spec n) {x : Vec n} (hx : x ∈ locus P)
    {d : ℕ} (hd : ringKrullDim (Local P hx) = d) :
    ∃ f : Pol d →ₐ[ℂ] Coord P, Function.Injective f ∧ f.IsIntegral := by
  obtain ⟨k,f,hi,hint,h,h'⟩ := normalization_bounds P hx
  rw [← local_krullDim P hx,hd] at h
  rw [hd] at h'
  have he : d = k := by exact_mod_cast le_antisymm h h'
  subst k
  exact ⟨f,hi,hint⟩

end
end ZilberPink.PrimeChart
