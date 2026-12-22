import ZilberPink.HeckeRatio.Bounds

/-!
# The finite fibers over a pole

Use the affine chart in which 1/x is regular. The leading equation
in y is monic with roots a(i), repeated with multiplicity as necessary.
Homogenization in y also gives the local estimate where y is large.
-/

namespace ZilberPink.Legendre.CM.PoleLimits

open MvPolynomial IncidenceCount Node.HeckeTarget
noncomputable section

structure Fiber where
  m : ℕ
  a : Fin m → ℂ
  Q : MvPolynomial (Fin 3) Coeff

/-- Write the equation after division by the penultimate power of x. -/
def Fiber.On (F : Fiber) (x y : ℂ) : Prop :=
  x ≠ 0 → ∀ s : ℂ, x * ∏ i, (s*(y-F.a i)) = aeval ![x⁻¹,s*y,s] F.Q

private theorem bounded (P : MvPolynomial (Fin 3) Coeff) :
    ∃ (D : ℕ) (B : ℝ), 0 < D ∧ 1 ≤ B ∧
      (∀ (V : ValuationSubring ℂ) (w : Fin 3 → ℂ), (∀ i, w i ∈ V) → (D:ℂ)*aeval w P ∈ V) ∧
      (∀ (σ : ℂ ≃+* ℂ) (w : Fin 3 → ℂ), (∀ i, ‖σ (w i)‖ ≤ 1) → ‖σ (aeval w P)‖ ≤ B) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨D,hD,hi⟩ := denominator c
    obtain ⟨B,hB⟩ := ((finite_conjugates (mem_algebraicClosure_iff.mp c.property)).image norm).bddAbove
    refine ⟨D,max B 1,hD,le_max_right ..,fun V w _ => ?_,fun σ w _ => ?_⟩
    · rw [aeval_C]
      have : IsIntegrallyClosedIn V.toSubring ℂ := inferInstanceAs (IsIntegrallyClosedIn V ℂ)
      exact ModularValuation.mem_of_integral V.toSubring hi
    rw [aeval_C]
    exact (hB ⟨_,⟨σ,rfl⟩,rfl⟩).trans (le_max_left ..)
  | add p q hp hq =>
    obtain ⟨d,A,hd,hA,ha,h₁⟩ := hp
    obtain ⟨e,B,he,hB,hb,h₂⟩ := hq
    refine ⟨d*e,A+B,mul_pos hd he,by linarith,fun V w hw => ?_,fun σ w hw => ?_⟩
    · rw [map_add,Nat.cast_mul]
      let R := V.toSubring
      change _ ∈ R
      convert R.add_mem (R.mul_mem (ha V w hw) (natCast_mem R e))
        (R.mul_mem (hb V w hw) (natCast_mem R d)) using 1; ring
    rw [map_add,map_add]
    exact (norm_add_le ..).trans (add_le_add (h₁ σ w hw) (h₂ σ w hw))
  | mul_X p i hp =>
    obtain ⟨d,A,hd,hA,ha,h₁⟩ := hp
    refine ⟨d,A,hd,hA,fun V w hw => ?_,fun σ w hw => ?_⟩
    · rw [map_mul,aeval_X,←mul_assoc]
      exact V.toSubring.mul_mem (ha V w hw) (hw i)
    rw [map_mul,aeval_X,map_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hw i)).trans (h₁ σ w hw)

theorem Fiber.denominator (F : Fiber) (hi : ∀ i, IsIntegral ℤ (F.a i)) :
    ∃ D : ℕ, 0 < D ∧ ∀ {x y : ℂ}, F.On x y → relatedJ x y → IsIntegral ℤ ((D:ℂ)*x) := by
  obtain ⟨D,_,hD,_,h,_⟩ := bounded F.Q
  refine ⟨D,hD,fun {x y} hxy ⟨n,hn,he⟩ => ?_⟩
  change _ ∈ (integralClosure ℤ ℂ).toSubring
  by_contra ht
  obtain ⟨V,_,ht⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn ht
  let R := V.toSubring
  have : IsIntegrallyClosedIn R ℂ := inferInstanceAs (IsIntegrallyClosedIn V ℂ)
  have hx : x ∉ R := fun hv => ht (R.mul_mem (natCast_mem R D) hv)
  have hy : y ∉ R := mt (ModularValuation.correspondence_iff R hn he).mpr hx
  have hx' : x ≠ 0 := fun hz => hx (hz.symm ▸ R.zero_mem)
  have hy' : y ≠ 0 := fun hz => hy (hz.symm ▸ R.zero_mem)
  have inv (z : ℂ) (hz : z ∉ R) : z⁻¹ ∈ R := (V.mem_or_inv_mem z).resolve_left hz
  have hu (i) : y-F.a i ≠ 0 ∧ y/(y-F.a i) ∈ R := by
    have h₁ := ModularValuation.mem_of_integral R (hi i)
    have h₂ : y-F.a i ∉ R := fun hv => hy (by simpa using R.add_mem hv h₁)
    have h₃ : y-F.a i ≠ 0 := fun hh => h₂ (hh.symm ▸ R.zero_mem)
    refine ⟨h₃,?_⟩
    rw [show y/(y-F.a i) = 1+F.a i*(y-F.a i)⁻¹ by field_simp;ring]
    exact R.add_mem R.one_mem (R.mul_mem h₁ (inv _ h₂))
  have hh := h V ![x⁻¹,y⁻¹*y,y⁻¹] (by
    intro i
    fin_cases i
    · exact inv _ hx
    · change y⁻¹*y ∈ V
      rw [inv_mul_cancel₀ hy'];exact V.one_mem
    exact inv _ hy)
  rw [←hxy hx',←mul_assoc] at hh
  have he' : (∏ i, y⁻¹*(y-F.a i))*(∏ i, y/(y-F.a i)) = 1 := by
    rw [←Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun i _ => by field_simp [(hu i).1])
  apply ht
  rw [←mul_one ((D:ℂ)*x),←he',←mul_assoc]
  exact R.mul_mem hh (R.prod_mem (fun i _ => (hu i).2))

theorem Fiber.away (F : Fiber) (ha : ∀ i, IsAlgebraic ℚ (F.a i)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (σ : ℂ ≃+* ℂ) {x y : ℂ}, F.On x y →
      ∀ {T : ℝ}, 1 ≤ T → (∀ i, 1 ≤ T*‖σ (y-F.a i)‖) →
      max ‖σ x‖ 1 ≤ C*T^F.m := by
  obtain ⟨_,B,_,hB,_,hb⟩ := bounded F.Q
  choose A hA using fun i => ((finite_conjugates (ha i)).image norm).bddAbove
  obtain ⟨D,hD⟩ := Finite.exists_le A
  let E := 1+|D|
  have hE : 1 ≤ E := le_add_of_nonneg_right (abs_nonneg _)
  let C := B*E^F.m
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hE)
  refine ⟨C,hC,fun σ {x y} hxy {T} hT ht => ?_⟩
  have hc := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hT (n:=F.m))
  apply max_le _ hc
  by_cases hx : ‖σ x‖ ≤ 1
  · exact hx.trans hc
  have hx' : x ≠ 0 := by rintro rfl;simp at hx
  let M := max ‖σ y‖ 1
  have hM : 1 ≤ M := le_max_right ..
  let s := σ.symm (↑(M⁻¹):ℂ)
  have hs : ‖σ s‖ = M⁻¹ := by simp [s,abs_of_nonneg (by positivity : 0 ≤ M)]
  have hg (i) : 1 ≤ (E*T)*‖σ (s*(y-F.a i))‖ := by
    have h₁ : ‖σ (F.a i)‖ ≤ |D| :=
      (hA i ⟨_,⟨σ,rfl⟩,rfl⟩).trans ((hD i).trans (le_abs_self _))
    have h₂ : ‖σ y‖ ≤ ‖σ (y-F.a i)‖+|D| := by
      rw [map_sub]
      exact (norm_le_norm_sub_add _ _).trans (add_le_add_right h₁ _)
    have h₃ := le_mul_of_one_le_left (norm_nonneg (σ (y-F.a i))) hT
    have h₄ := le_mul_of_one_le_right (abs_nonneg D) (ht i)
    have hv : M ≤ (E*T)*‖σ (y-F.a i)‖ := by
      unfold M E
      apply max_le <;> nlinarith only [ht i,h₂,h₃,h₄,abs_nonneg D]
    rw [map_mul,norm_mul,hs,mul_left_comm,le_inv_mul_iff₀ (by positivity : 0 < M),mul_one]
    exact hv
  have hp : 1 ≤ (E*T)^F.m*‖σ (∏ i, s*(y-F.a i))‖ := by
    have := Finset.one_le_prod (s:=Finset.univ) (fun i _ => hg i)
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_fin] at this
    rw [map_prod,norm_prod]
    exact this
  have hh := hb σ ![x⁻¹,s*y,s] (by
    intro i
    fin_cases i
    · change ‖σ (x⁻¹)‖ ≤ 1
      rw [map_inv₀,norm_inv]
      exact inv_le_one_of_one_le₀ (le_of_not_ge hx)
    · change ‖σ (s*y)‖ ≤ 1
      rw [map_mul,norm_mul,hs,inv_mul_le_iff₀ (by positivity : 0 < M),mul_one]
      exact le_max_left ..
    change ‖σ s‖ ≤ 1
    rw [hs];exact inv_le_one_of_one_le₀ hM)
  rw [←hxy hx',map_mul,norm_mul] at hh
  calc
    _ ≤ ‖σ x‖*((E*T)^F.m*‖σ (∏ i, s*(y-F.a i))‖) := le_mul_of_one_le_right (norm_nonneg _) hp
    _ ≤ (E*T)^F.m*B := by rw [mul_left_comm];exact mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by unfold C;rw [mul_pow];ring

end
end ZilberPink.Legendre.CM.PoleLimits

/-!
# Writing the affine equation in the chart at infinity

The top coefficient in x factors as a product over the limits.
The remaining coefficients have degree in y at most the length
of this list. Multiplicities are allowed.
-/

namespace ZilberPink.Legendre.CM.PoleLimits
open MvPolynomial Node.HeckeTarget
noncomputable section

variable {m d : ℕ} (a : Fin m → ℂ) (c : Fin (d+1) → Fin (m+1) → Coeff)

def expansion : Fiber :=
  ⟨m,a,∑ i, ∑ j, C (c i j) * X 0^(d-i.val) * X 1^j.val * X 2^(m-j.val)⟩

theorem on_expansion {x y : ℂ}
    (h : x^(d+1) * (∏ i, (y-a i)) = ∑ i, ∑ j, (c i j:ℂ)*x^i.val*y^j.val) :
    (expansion a c).On x y := by
  intro hx s
  have hp (i : Fin (d+1)) : x^d * x⁻¹^(d-i.val) = x^i.val := by
    rw [inv_pow,mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hx),←pow_add,Nat.add_sub_of_le (by omega)]
  have hq (j : Fin (m+1)) : s^j.val*s^(m-j.val) = s^m := by
    rw [←pow_add,Nat.add_sub_of_le (by omega)]
  change x * (∏ i, s*(y-a i)) = aeval ![x⁻¹,s*y,s] (∑ i, ∑ j, C (c i j) * X 0^(d-i.val) * X 1^j.val * X 2^(m-j.val))
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_fin]
  apply mul_left_cancel₀ (pow_ne_zero d hx)
  rw [show x^d*(x*(s^m*∏ i, (y-a i))) = s^m*(x^(d+1)*∏ i, (y-a i)) by rw [pow_succ];ring,h]
  simp only [map_sum,map_mul,map_pow,aeval_X,aeval_C,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change s^m*((c i j:ℂ)*x^i.val*y^j.val) =
    x^d*((c i j:ℂ)*x⁻¹^(d-i.val)*(s*y)^j.val*s^(m-j.val))
  rw [mul_pow,←hp,←hq]
  ring

def reciprocal (ξ η B : Coeff) : Fiber :=
  ⟨1,fun _ => η,C ξ * X 1 + C (B-ξ*η) * X 2⟩

theorem on_reciprocal (ξ η B : Coeff) {x y : ℂ} (h : (x-ξ)*(y-η) = B) :
    (reciprocal ξ η B).On x y := by
  intro _ s
  change x * (∏ _ : Fin 1, s*(y-(η:ℂ))) = aeval ![x⁻¹,s*y,s] (C ξ * X 1 + C (B-ξ*η) * X 2)
  rw [Fin.prod_univ_one,map_add,map_mul,map_mul,aeval_C,aeval_X,aeval_C,aeval_X]
  change x*(s*(y-(η:ℂ))) = (ξ:ℂ)*(s*y)+((B:ℂ)-ξ*η)*s
  linear_combination s*h

end
end ZilberPink.Legendre.CM.PoleLimits
