import ZilberPink.RamifiedReturns
import ZilberPink.LocalPacketPrime
import ZilberPink.HeightDenominator

/-!
# Fine returns for superelliptic covers without prescribing a prime

A single nonzero integral multiple of the linear
terms controls the choice of prime. The resulting
projected value works for all powers and all
polynomials with such a linear term.
-/

/-!
## A small prime avoiding a specified algebraic integer

Clear the inverse using a rational integer bounded
by the multiplicative height. A prime dividing
one plus this denominator works.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Plane

open Polynomial
noncomputable section
open scoped NumberField

variable {E : Type} [Field E] [NumberField E]

theorem exists_prime_over {p : ℕ} (hp : Nat.Prime p) :
    ∃ P : Ideal (𝓞 E), P.IsPrime ∧ (p:𝓞 E) ∈ P := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  let I := Ideal.span ({(p:ℤ)} : Set ℤ)
  letI : I.IsPrime := by unfold I; infer_instance
  obtain ⟨P,_,hp,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral I (⊥ : Ideal (𝓞 E)) (by
    intro a ha
    change (a:𝓞 E) = 0 at ha
    rw [Int.cast_eq_zero.mp ha]
    exact I.zero_mem)
  have hh : (p:ℤ) ∈ I := Ideal.subset_span (Set.mem_singleton _)
  rw [← he] at hh
  exact ⟨P,hp,by simpa only [Ideal.mem_comap,map_natCast] using hh⟩

theorem exists_prime_away {c : 𝓞 E} (hc : c ≠ 0) :
    ∃ (p : ℕ) (P : Ideal (𝓞 E)), Nat.Prime p ∧ P.IsPrime ∧ (p:𝓞 E) ∈ P ∧ c ∉ P ∧
      (p:ℝ) ≤ 1+Height.mulHeight₁ (algebraMap (𝓞 E) E c) := by
  let x := algebraMap (𝓞 E) E c
  have hx : x ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).mpr hc
  obtain ⟨n,hn,hb,hz⟩ := ProjectiveHeight.exists_denominator x⁻¹
  let v : 𝓞 E := ⟨(n:E)*x⁻¹,hz⟩
  have he : v*c = n := by
    apply Subtype.ext
    change ((n:E)*x⁻¹)*x = n
    rw [mul_assoc,inv_mul_cancel₀ hx,mul_one]
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show n+1 ≠ 1 by omega)
  obtain ⟨P,hP,hp'⟩ := exists_prime_over (E:=E) hp
  letI := hP
  refine ⟨p,P,hp,hP,hp',?_,?_⟩
  · intro hv
    have h₁ : (n:𝓞 E) ∈ P := he ▸ P.mul_mem_left v hv
    have h₂ : ((n+1:ℕ):𝓞 E) ∈ P := by
      obtain ⟨m,hm⟩ := hd
      rw [hm,Nat.cast_mul]
      exact P.mul_mem_right _ hp'
    exact P.one_notMem (by simpa only [Nat.cast_add_one,add_sub_cancel_left] using P.sub_mem h₂ h₁)
  · rw [Height.mulHeight₁_inv] at hb
    have hv : (p:ℝ) ≤ n+1 := by exact_mod_cast Nat.le_of_dvd (by omega) hd
    linarith

end
end ZilberPink.Precision.LineApprox.LocalPacket.Plane

/-! ## Superelliptic covers -/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Plane

open Polynomial
noncomputable section
open scoped NumberField

open Separation
open Filter Coordinates
open scoped Topology

variable {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ C : ℝ} {x : ℕ → Vec 1}

theorem exists_radical_returns (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hi : IndependentResidue L u g x) (hk : g < κ)
    (hx : ∀ᶠ a in (L : Filter ℕ), ‖x a 0‖ ≤ C) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ᶠ a in (L : Filter ℕ), ∀ (E : CoeffField) [NumberField E],
      Gaussian.field ≤ E → (Module.finrank ℚ E:ℝ) ≤ fineScale u δ a → Generated E (fineScale u δ a) →
        ∀ c : 𝓞 E, c ≠ 0 → Height.logHeight₁ (algebraMap (𝓞 E) E c) + 1 ≤ fineScale u δ a →
          ∃ (z : ℂ) (d h : ℕ), ‖x a 0-z‖ < fineRadius u κ a ∧
            Locus.ArithmeticCost (fun _ : Fin 1 => z) d h ∧
            (d:ℝ)*(h+(u a:ℝ)^ε) ≤ (fineScale u κ a)^(1-ε) ∧
            ∀ (q : Polynomial (𝓞 E)) (n : ℕ), 0 < n → q.eval 0 ∣ c →
              PacketBound E z (h+(u a:ℝ)^ε) ((fineScale u κ a)^(1-ε))
                (X^n - Polynomial.C (z * (q.map (base E)).eval z)) := by
  obtain ⟨ε,δ,hε,hδ,h⟩ := exists_plane_returns hu hm hi hk hx
  refine ⟨ε,δ,hε,hδ,?_⟩
  filter_upwards [h] with a ha E hE hG hr hgen c hc hh
  obtain ⟨p,P,hp,hP,hp',hc',hb⟩ := exists_prime_away hc
  let t := algebraMap (𝓞 E) E c
  have hk : (p:ℝ) ≤ Real.exp (fineScale u δ a) := calc
    _ ≤ 1+Height.mulHeight₁ t := hb
    _ ≤ Real.exp (Height.logHeight₁ t + 1) := by
      rw [Real.exp_add,Height.logHeight₁_eq_log_mulHeight₁,Real.exp_log (Height.mulHeight₁_pos _)]
      nlinarith only [Real.add_one_le_exp 1,Height.one_le_mulHeight₁ t]
    _ ≤ _ := Real.exp_le_exp.mpr hh
  obtain ⟨z,m,b,_,_,_,hz,hJ,hK,hS⟩ := ha E hG hr hgen P hP p hp.pos hk hp'
  refine ⟨z,_,b,hz,hJ,by simpa only [Nat.cast_mul] using hK,fun q n hn hq => ?_⟩
  have hv : q.coeff 0 ∉ P := by
    rw [coeff_zero_eq_eval_zero]
    obtain ⟨u,hu⟩ := hq
    exact fun h => hc' (hu.symm ▸ P.mul_mem_right u h)
  rw [← radical_fiber]
  exact hS _ _ (ramification_radical hn hv)

end
end ZilberPink.Precision.LineApprox.LocalPacket.Plane
