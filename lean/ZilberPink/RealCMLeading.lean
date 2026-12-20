import ZilberPink.RealCMConjugates
import ZilberPink.DistinctDegrees

/-!
# Leading-form test for simultaneous singular moduli

If there are infinitely many simultaneous CM lifts in the zero set
of an arbitrary complex polynomial system, all leading forms have
a common nonzero real root after one field automorphism.
-/

namespace ZilberPink.Legendre.RealCM

open Set Coordinates MvPolynomial
noncomputable section
variable {k : ℕ}

def leading (p : Poly k) : Poly k := homogeneousComponent p.totalDegree p

theorem leading_map (p : Poly k) (σ : ℂ ≃+* ℂ) :
    leading (p.map σ.toRingHom) = (leading p).map σ.toRingHom := by
  have hd : (p.map σ.toRingHom).totalDegree = p.totalDegree := by
    unfold totalDegree
    rw [support_map_of_injective p σ.injective]
  unfold leading
  rw [hd]
  ext i
  simp only [coeff_map,coeff_homogeneousComponent]
  split_ifs <;> simp

private def scaled (p : Poly k) (u : ℝ × Vec k) : ℂ :=
  ∑ i ∈ Finset.range (p.totalDegree + 1), (u.1:ℂ)^(p.totalDegree - i) * eval u.2 (homogeneousComponent i p)

private theorem scaled_continuous (p : Poly k) : Continuous (scaled p) :=
  continuous_finsetSum _ (fun i _ => ((Complex.continuous_ofReal.comp continuous_fst).pow _).mul
    ((homogeneousComponent i p).continuous_eval.comp continuous_snd))

private theorem scaled_zero (p : Poly k) (v : Vec k) : scaled p (0,v) = eval v (leading p) := by
  unfold scaled
  rw [Finset.sum_eq_single p.totalDegree]
  · simp [leading]
  · intro i hi hn
    have h := Finset.mem_range.mp hi
    simp only [Complex.ofReal_zero,zero_pow (show p.totalDegree - i ≠ 0 by omega),zero_mul]
  · simp

private theorem scaled_apply (p : Poly k) (a : ℝ) (v : Vec k) :
    scaled p (a,a • v) = (a:ℂ)^p.totalDegree * eval v p := by
  have he : a • v = (a:ℂ) • v := funext fun _ => Complex.real_smul
  have hp : eval v p = ∑ i ∈ Finset.range (p.totalDegree + 1), eval v (homogeneousComponent i p) := by
    rw [←map_sum,sum_homogeneousComponent]
  rw [he,scaled,hp,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Chow.eval_smul_of_homogeneous (homogeneousComponent_isHomogeneous i p),←mul_assoc,←pow_add,
    Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

theorem HasRealDirection.leading_forms {A : Set (Vec k)} (h : HasRealDirection A) :
    ∃ v : Vec k, ‖v‖ = 1 ∧ (∀ i, (v i).im = 0) ∧
      ∀ p : Poly k, (∀ y ∈ A, eval y p = 0) → eval v (leading p) = 0 := by
  obtain ⟨v,hv,hi,hm⟩ := h
  refine ⟨v,hv,hi,fun p hp => ?_⟩
  rw [←scaled_zero]
  have hc : IsClosed {u | scaled p u = 0} := isClosed_eq (scaled_continuous p) continuous_const
  refine closure_minimal ?_ hc hm
  rintro ⟨a,x⟩ ⟨y,hy,_,he⟩
  change x = a • y at he
  change scaled p (a,x) = 0
  rw [he,scaled_apply,hp y hy,mul_zero]

theorem real_common_zero_of_infinite {E : Set (Poly k)} (h : (simultaneous (zeros E)).Infinite) :
    ∃ (σ : ℂ ≃+* ℂ) (v : Vec k), ‖v‖ = 1 ∧ (∀ i, (v i).im = 0) ∧
      ∀ p ∈ E, eval v ((leading p).map σ.toRingHom) = 0 := by
  obtain ⟨σ,hσ⟩ := direction_of_infinite_zeros h
  obtain ⟨v,hv,hi,he⟩ := hσ.leading_forms
  exact ⟨σ,v,hv,hi,fun p hp => leading_map p σ ▸ he _ (fun _ hx => eval_conjugate hx hp)⟩

def SeparatesReal (E : Set (Poly k)) : Prop :=
  ∀ (σ : ℂ ≃+* ℂ) (v : Vec k), ‖v‖ = 1 → (∀ i, (v i).im = 0) →
    ∃ p ∈ E, eval v ((leading p).map σ.toRingHom) ≠ 0

theorem finite_of_leading {E : Set (Poly k)} (h : SeparatesReal E) :
    (simultaneous (zeros E)).Finite := by
  by_contra hn
  obtain ⟨σ,v,hv,hi,hh⟩ := real_common_zero_of_infinite hn
  obtain ⟨p,hp,h'⟩ := h σ v hv hi
  exact h' (hh p hp)

theorem finite_singular_of_leading {E : Set (Poly k)} (h : SeparatesReal E) :
    {v ∈ zeros E | ∀ i, v i ∈ Andre.singular}.Finite := by
  refine ((finite_of_leading h).image (fun u => jInvariant ∘ u)).subset ?_
  rintro v ⟨hv,he⟩
  rw [Andre.singular_eq] at he
  choose u hu h' using he
  have ht : jInvariant ∘ u = v := funext h'
  exact ⟨u,⟨hu,ht.symm ▸ hv⟩,ht⟩

theorem separatesReal_of_rational {E : Set (Poly k)}
    (h : ∀ v : Vec k, ‖v‖ = 1 → (∀ i, (v i).im = 0) →
      ∃ p ∈ E, (∀ i, ∃ q : ℚ, (q:ℂ) = (leading p).coeff i) ∧ eval v (leading p) ≠ 0) :
    SeparatesReal E := by
  intro σ v hv hi
  obtain ⟨p,hp,hr,he⟩ := h v hv hi
  refine ⟨p,hp,?_⟩
  have ht : (leading p).map σ.toRingHom = leading p := by
    ext i
    obtain ⟨q,hq⟩ := hr i
    rw [coeff_map,←hq,map_ratCast]
  rwa [ht]

end
end ZilberPink.Legendre.RealCM
