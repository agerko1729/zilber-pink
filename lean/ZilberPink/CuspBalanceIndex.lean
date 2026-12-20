import ZilberPink.CuspBalancePrincipal
import ZilberPink.CMIndexGalois

/-!
# Simultaneously principal conjugates on a balanced cusp

The larger weighted discriminant supplies a dominant conjugate. Unless
both indices are bounded, the two conjugate periods are principal with
proportional imaginary parts, giving a correspondence of fixed determinant.
-/

namespace ZilberPink.Legendre.CuspBalance

open Filter CM Delta Set
open scoped Topology
noncomputable section

variable {d e : ℕ} {F : ℂ → ℂ → Prop}

def StableBalance (d e : ℕ) (F : ℂ → ℂ → Prop) : Prop :=
  ∃ G : ℂ → ℂ → Prop, Balanced d e G ∧
    ∀ x ∈ exceptional, ∀ y ∈ exceptional, F (jInvariant x) (jInvariant y) →
      ∀ σ : ℂ ≃+* ℂ, G (jInvariant (σ x)) (jInvariant (σ y))

theorem StableBalance.swap (h : StableBalance d e F) : StableBalance e d (fun y x => F x y) := by
  obtain ⟨G,h,hG⟩ := h
  exact ⟨_,h.swap,fun y hy x hx => hG x hx y hy⟩

theorem StableBalance.dominant (h : StableBalance d e F) (hd : 0 < d) (he : 0 < e) :
    ∃ B : ℕ, ∀ x ∈ exceptional, ∀ y ∈ exceptional, F (jInvariant x) (jInvariant y) →
      e^2*discIndex y ≤ d^2*discIndex x → B < d^2*discIndex x →
      e^2*discIndex y = d^2*discIndex x ∧ ∃ σ : ℂ ≃+* ℂ,
        σ (jInvariant x) = modulus (discIndex x) ∧ σ (jInvariant y) = modulus (discIndex y) := by
  obtain ⟨G,h,hG⟩ := h
  obtain ⟨B,hB⟩ := eventually_atTop.mp (h.principal hd he)
  refine ⟨d^2*B,fun x hx y hy hf hle hlt => ?_⟩
  obtain ⟨σ,hσ⟩ := conjugate_dominant hx
  have hn : B ≤ discIndex x := (lt_of_mul_lt_mul_left hlt (Nat.zero_le _)).le
  have hk := parameterPoints_stable (mem_discIndex hy) σ
  have hJ := J_patch _ (Patch.covers hk.1.1 hk.1.2.1)
  have hr := hG x hx y hy hf σ
  rw [hσ,← hJ] at hr
  obtain ⟨heq,hz⟩ := hB _ hn _ hle _ (primitivePoints_subset _ hk.2) hr
  exact ⟨heq,σ,(map_jInvariant σ x).trans hσ,by rw [map_jInvariant,← hJ,hz]; rfl⟩

theorem StableBalance.principal_pair (h : StableBalance d e F) (hd : 0 < d) (he : 0 < e) :
    ∃ B : ℕ, ∀ x ∈ exceptional, ∀ y ∈ exceptional, F (jInvariant x) (jInvariant y) →
      (discIndex x ≤ B ∧ discIndex y ≤ B) ∨
      (e^2*discIndex y = d^2*discIndex x ∧ ∃ σ : ℂ ≃+* ℂ,
        σ (jInvariant x) = modulus (discIndex x) ∧ σ (jInvariant y) = modulus (discIndex y)) := by
  obtain ⟨A,hA⟩ := h.dominant hd he
  obtain ⟨B,hB⟩ := h.swap.dominant he hd
  refine ⟨max A B,fun x hx y hy hf => ?_⟩
  have hu := Nat.le_mul_of_pos_left (discIndex x) (pow_pos hd 2)
  have hv := Nat.le_mul_of_pos_left (discIndex y) (pow_pos he 2)
  rcases le_total (e^2*discIndex y) (d^2*discIndex x) with hle | hle
  · by_cases hh : A < d^2*discIndex x
    · exact .inr (hA x hx y hy hf hle hh)
    exact .inl ⟨by omega,by omega⟩
  by_cases hh : B < e^2*discIndex y
  · obtain ⟨ht,σ,hy',hx'⟩ := hB y hy x hx hf hle hh
    exact .inr ⟨ht.symm,σ,hx',hy'⟩
  exact .inl ⟨by omega,by omega⟩

theorem principal_match {n m : ℕ} (he : 0 < e) (hn : 0 < (CM.principal n).im) (hh : e^2*m = d^2*n) :
    Correspondence (4*d*e) (modulus n) (modulus m) := by
  have hr : (e:ℝ)*Real.sqrt m = (d:ℝ)*Real.sqrt n := by rw [← sqrt_scaled,hh,sqrt_scaled]
  have hc : (e:ℂ)*(Real.sqrt m:ℂ) = (d:ℂ)*(Real.sqrt n:ℂ) := by exact_mod_cast hr
  let A : MatZ := !![2*d,(e:ℤ)*(m%2:ℕ)-(d:ℤ)*(n%2:ℕ);0,2*e]
  have ha : A.det = (4*d*e:ℕ) := by simp [A,Matrix.det_fin_two]; ring
  have hf : frac A (CM.principal n) = CM.principal m := by
    have he' : (e:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
    have hr' (k : ℕ) : ((↑k % 2 : ℤ) : ℂ) = (↑(k%2:ℕ) : ℂ) := by
      norm_cast
    simp [frac,row,A,CM.principal,hr']
    field_simp
    linear_combination -Complex.I * hc
  exact ⟨_,hn,rfl,A,ha,by rw [hf]; rfl⟩

theorem StableBalance.finite_off_match (h : StableBalance d e F) (hd : 0 < d) (he : 0 < e) :
    {t : ℂ × ℂ | t.1 ∈ exceptional ∧ t.2 ∈ exceptional ∧ F (jInvariant t.1) (jInvariant t.2) ∧
      ¬ Correspondence (4*d*e) (jInvariant t.1) (jInvariant t.2)}.Finite := by
  obtain ⟨B,hB⟩ := h.principal_pair hd he
  apply ((finite_discIndex B).prod (finite_discIndex B)).subset
  rintro ⟨x,y⟩ ⟨hx,hy,hf,hn⟩
  rcases hB x hx y hy hf with hb | ⟨hr,σ,hx',hy'⟩
  · exact ⟨⟨hx,hb.1⟩,⟨hy,hb.2⟩⟩
  exfalso
  apply hn
  apply (correspondence_map_iff (by positivity) σ _ _).mp
  rw [hx',hy']
  have hp := principal_mem_primitivePoints (primitivePoints_subset _ (mem_discIndex hx).2)
  exact principal_match he (points_upper (primitivePoints_subset _ hp)) hr

end
end ZilberPink.Legendre.CuspBalance
