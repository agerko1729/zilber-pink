import ZilberPink.ACDFlow
import ZilberPink.ACDStep

/-!
# Quantitative descent through a nilpotent grading

Work over the reals to separate the two terms of the complex
Hodge test. The constants are independent of the vector and
the logarithmic coordinate.
-/

namespace ZilberPink.Coordinates.WeightDescent.Model
noncomputable section

open private factor from ZilberPink.ACDModel
open private expand from ZilberPink.ACDStep

private theorem factor_bound {E F G : Type} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : E →ₗ[ℝ] F) (B : E →ₗ[ℝ] G) (h : ∀ x, A x = 0 → B x = 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x, ‖B x‖ ≤ C*‖A x‖ := by
  obtain ⟨L,hL⟩ := factor A B h
  let K : F →L[ℝ] G := ⟨L,L.continuous_of_finiteDimensional⟩
  refine ⟨max 1 ‖K‖,le_max_left ..,fun x => ?_⟩
  rw [← hL x]
  exact (K.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))

variable {I : Type} [Fintype I] (D : Model I) {j : ℕ}

private theorem recovery_bound (hj : j < D.d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : ℝ) (a : Space I), a ∈ D.W → star a = a → D.J j (D.N a) = 0 →
      ∀ (b : Space I), star b = b → ‖D.P j a‖ ≤ K → ‖D.J j b‖ ≤ K →
        ‖D.P (j+1) (b + Complex.I • D.N a)‖ ≤ K →
          ‖D.J (j+1) b‖ ≤ C*K ∧ ‖D.J (j+1) (D.N a)‖ ≤ C*K := by
  let U : Submodule ℝ (Space I × Space I) :=
    { carrier := {p | p.1 ∈ D.W ∧ star p.1 = p.1 ∧ D.J j (D.N p.1) = 0 ∧
        star p.2 = p.2}
      zero_mem' := by simp
      add_mem' := by
        rintro x y ⟨hx,hx₁,hx₃,hx₄⟩ ⟨hy,hy₁,hy₃,hy₄⟩
        refine ⟨D.W.add_mem hx hy,?_⟩
        simp [hx₁,hx₃,hx₄,hy₁,hy₃,hy₄]
      smul_mem' := by
        rintro c x ⟨hx,hx₁,hx₃,hx₄⟩
        refine ⟨(D.W.restrictScalars ℝ).smul_mem c hx,?_⟩
        simp [real_smul_star hx₁,real_smul_star hx₄,hx₃] }
  let Z := LinearMap.fst ℂ (Space I) (Space I)
  let Y := LinearMap.snd ℂ (Space I) (Space I)
  let A' := (D.P (j+1)).comp (Y + Complex.I • D.N.comp Z)
  let A := (((D.P j).comp Z).prod (((D.J j).comp Y).prod A')).restrictScalars ℝ
  let B := (((D.J (j+1)).comp Y).prod ((D.J (j+1)).comp (D.N.comp Z))).restrictScalars ℝ
  have hh (p : U) (h : (A.comp U.subtype) p = 0) : (B.comp U.subtype) p = 0 := by
    obtain ⟨hw,ha,hn,hb⟩ := p.property
    have ht := congrArg Prod.fst h
    have hh := congrArg Prod.snd h
    obtain ⟨h₁,h₂⟩ := D.opposed j hj _ hw ha ht hn _ hb (congrArg Prod.fst hh) (congrArg Prod.snd hh)
    exact Prod.ext h₁ h₂
  obtain ⟨C,hC,h⟩ := factor_bound _ _ hh
  refine ⟨C,hC,fun K a hw ha hn b hb hp hj' he => ?_⟩
  have ht := h ⟨(a,b),hw,ha,hn,hb⟩
  change max ‖D.J (j+1) b‖ ‖D.J (j+1) (D.N a)‖ ≤ C * max ‖D.P j a‖
    (max ‖D.J j b‖ ‖D.P (j+1) (b + Complex.I • D.N a)‖) at ht
  exact max_le_iff.mp (ht.trans (mul_le_mul_of_nonneg_left (max_le hp (max_le hj' he))
    (zero_le_one.trans hC)))

private theorem linear_step (hj : j < D.d) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (m : ℕ) (K : ℝ) (z : ℂ) (u : Space I), 1 ≤ K →
      B*K < z.im → u ∈ D.W → star u = u → D.J j (D.N u) = 0 → ‖D.J j u‖ ≤ K →
      (D.J (j+1) (D.N u) ≠ 0 → ε ≤ ‖D.J (j+1) (D.N u)‖) →
      (∀ i ≤ D.d, z.im*‖D.P i (D.flow m z u)‖ ≤ K) →
      D.J (j+1) (D.N u) = 0 ∧ ‖D.J (j+1) u‖ ≤ B*K := by
  obtain ⟨C,hC,h⟩ := D.recovery_bound hj
  let B := max C (C/ε)
  have h₁ : 1 ≤ B := hC.trans (le_max_left ..)
  refine ⟨B,h₁,?_⟩
  intro m K z u hK hz hw hr hn hb hgap ht
  have hy : 1 ≤ z.im := (one_le_mul_of_one_le_of_one_le h₁ hK).trans hz.le
  have hy' := zero_le_one.trans hy
  let a := z.im • u
  let b := u + z.re • D.N u
  have ha₀ : a ∈ D.W := (D.W.restrictScalars ℝ).smul_mem _ hw
  have ha : D.J j (D.N a) = 0 := by simp only [a,map_real,hn,smul_zero]
  have hbr : star b = b := by simp only [b,star_add,hr,real_smul_star (D.real _ hr)]
  have hpa : ‖D.P j a‖ ≤ K := by
    rw [show a=z.im • u from rfl,map_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg hy',
      ←D.zero_order hj.le hn m z]
    exact ht j hj.le
  have hjb : ‖D.J j b‖ ≤ K := by simpa only [b,map_add,map_real,hn,smul_zero,add_zero] using hb
  have he : b + Complex.I • D.N a = u + z • D.N u := by
    simp only [a,b,map_real,add_assoc,expand]
  have hh : ‖D.P (j+1) (b + Complex.I • D.N a)‖ ≤ K := by
    rw [he,←D.next_order hj rfl hn m z]
    exact (le_mul_of_one_le_left (norm_nonneg _) hy).trans (ht (j+1) hj)
  obtain ⟨hx,ht'⟩ := h K a ha₀ (real_smul_star hr _) ha b hbr hpa hjb hh
  have hn' : D.J (j+1) (D.N u) = 0 := by
    by_contra hn'
    simp only [a,map_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg hy'] at ht'
    have hu := (mul_le_mul_of_nonneg_left (hgap hn') hy').trans ht'
    have hc : C ≤ B*ε := (div_le_iff₀ hε).mp (le_max_right ..)
    have hv := mul_le_mul_of_nonneg_right hc (zero_le_one.trans hK)
    exact (mul_lt_mul_of_pos_right hz hε).not_ge (hu.trans (hv.trans_eq (by ring)))
  simp only [b,map_add,map_real,hn',smul_zero,add_zero] at hx
  exact ⟨hn',hx.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (zero_le_one.trans hK))⟩

theorem linear_depth {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (m : ℕ) (K : ℝ) (z : ℂ) (u : Space I),
      1 ≤ K → B*K < z.im → u ∈ D.W → star u = u → ‖D.J 0 u‖ ≤ K →
      (∀ j ≤ D.d, D.J j (D.N u) ≠ 0 → ε ≤ ‖D.J j (D.N u)‖) →
      (∀ j ≤ D.d, z.im*‖D.P j (D.flow m z u)‖ ≤ K) →
      D.N u = 0 ∧ ‖u‖ ≤ B*K := by
  have aux (j : ℕ) (hj : j ≤ D.d) :
      ∃ B : ℝ, 1 ≤ B ∧ ∀ (m : ℕ) (K : ℝ) (z : ℂ) (u : Space I),
        1 ≤ K → B*K < z.im → u ∈ D.W → star u = u → ‖D.J 0 u‖ ≤ K →
        (∀ i ≤ D.d, D.J i (D.N u) ≠ 0 → ε ≤ ‖D.J i (D.N u)‖) →
        (∀ i ≤ D.d, z.im*‖D.P i (D.flow m z u)‖ ≤ K) →
        D.J j (D.N u) = 0 ∧ ‖D.J j u‖ ≤ B*K := by
    induction j with
    | zero =>
      exact ⟨1,le_rfl,fun _ _ _ u _ _ hw _ hh _ _ => ⟨D.first u hw,by simpa using hh⟩⟩
    | succ j ih =>
      obtain ⟨C,hC,h⟩ := ih (by omega)
      obtain ⟨B,hB,ht⟩ := D.linear_step (by omega : j < D.d) hε
      refine ⟨B*C,one_le_mul_of_one_le_of_one_le hB hC,?_⟩
      intro m K z u hK hz hw hr hh hg he
      rw [mul_assoc] at hz ⊢
      have h₁ : K ≤ C*K := le_mul_of_one_le_left (zero_le_one.trans hK) hC
      have h₂ : C*K ≤ B*(C*K) := le_mul_of_one_le_left ((zero_le_one.trans hK).trans h₁) hB
      obtain ⟨hn,hu⟩ := h m K z u hK (h₂.trans_lt hz) hw hr hh hg he
      exact ht m (C*K) z u (hK.trans h₁) hz hw hr hn hu (hg _ hj) (fun i hi => (he i hi).trans h₁)
  obtain ⟨C,hC,ht⟩ := aux D.d le_rfl
  obtain ⟨B,hB,h⟩ := factor_bound ((D.J D.d).restrictScalars ℝ) LinearMap.id
    (fun x hx => D.last (hx.trans (map_zero _).symm))
  refine ⟨B*C,one_le_mul_of_one_le_of_one_le hB hC,?_⟩
  intro m K z u hK hz hw hr hh hg he
  rw [mul_assoc] at hz ⊢
  have hl : C*K ≤ B*(C*K) := le_mul_of_one_le_left (by positivity) hB
  obtain ⟨hn,hu⟩ := ht m K z u hK (hl.trans_lt hz) hw hr hh hg he
  exact ⟨D.last (hn.trans (map_zero _).symm),
    (h u).trans (mul_le_mul_of_nonneg_left hu (zero_le_one.trans hB))⟩

end
end ZilberPink.Coordinates.WeightDescent.Model
