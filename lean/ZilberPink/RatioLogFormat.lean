import ZilberPink.RatioLogCell
import ZilberPink.HeightDenominator
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# A degree and denominator format for algebraic complex numbers
-/

namespace ZilberPink.RatioLog

open NumberField
open scoped NumberField
noncomputable section

open Filter IntermediateField

def Scaled {K : Type} [Field K] (x : K) (m : ℕ) : Prop :=
  ∃ a : ℕ, 0 < a ∧ a ≤ 2^m ∧ Sized ((a:K)*x) m

def Bounded (x : ℂ) (D m : ℕ) : Prop :=
  ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (u : K),
    (u:ℂ) = x ∧ Module.finrank ℚ K ≤ D ∧ Scaled u m

variable {K E : Type} [Field K] [Field E] {x : K} {m n : ℕ}

theorem Sized.map (h : Sized x m) (f : K →+* E) : Sized (f x) m :=
  ⟨h.integral.map f.toIntAlgHom,fun σ => h.bound (σ.comp f)⟩

theorem Scaled.map (h : Scaled x m) (f : K →+* E) : Scaled (f x) m := by
  obtain ⟨a,ha,hb,hc⟩ := h
  exact ⟨a,ha,hb,by simpa only [map_mul,map_natCast] using hc.map f⟩

theorem Scaled.mono (h : Scaled x m) (hm : m ≤ n) : Scaled x n := by
  obtain ⟨a,ha,hb,hc⟩ := h
  exact ⟨a,ha,hb.trans (Nat.pow_le_pow_right (by decide) hm),hc.mono hm⟩

theorem exists_scaled [NumberField K] (x : K) : ∃ m, Scaled x m := by
  obtain ⟨a,ha,_,hi⟩ := ProjectiveHeight.exists_denominator x
  obtain ⟨m,hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    (eventually_ge_atTop (max (a:ℝ) (Height.mulHeight₁ ((a:K)*x))))).exists
  have hb : (a:ℝ) ≤ 2^m := (le_max_left ..).trans hm
  exact ⟨m,a,ha,by exact_mod_cast hb,hi,fun σ =>
    (HeightBox.norm_embedding_le_mulHeight₁ σ _).trans ((le_max_right ..).trans hm)⟩

theorem exists_bounded {z : ℂ} (h : IsAlgebraic ℚ z) : ∃ d m, Bounded z d m := by
  let F := ℚ⟮z⟯
  have : FiniteDimensional ℚ F := adjoin.finiteDimensional h.isIntegral
  have : NumberField F := NumberField.of_module_finite ℚ F
  let x : F := ⟨z,mem_adjoin_simple_self ℚ z⟩
  obtain ⟨m,hm⟩ := exists_scaled x
  exact ⟨Module.finrank ℚ F,m,F,inferInstance,x,rfl,le_rfl,hm⟩

theorem Bounded.mono {z : ℂ} {d k : ℕ} (h : Bounded z d m) (hd : d ≤ k) (hm : m ≤ n) :
    Bounded z k n := by
  obtain ⟨F,hF,x,he,hr,hx⟩ := h
  exact ⟨F,hF,x,he,hr.trans hd,hx.mono hm⟩

theorem Bounded.join {α β : ℂ} {d e : ℕ} (hα : Bounded α d m) (hβ : Bounded β e n) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (x y : F),
      (x:ℂ) = α ∧ (y:ℂ) = β ∧ Module.finrank ℚ F ≤ d*e ∧ Nonempty (Costs x y m n) := by
  obtain ⟨K,hK,x,hx,hd,hx'⟩ := hα
  obtain ⟨E,hE,y,hy,he,hy'⟩ := hβ
  letI := hK
  letI := hE
  let F := K ⊔ E
  have : NumberField F := NumberField.of_module_finite ℚ F
  let f := (inclusion (show K ≤ F from le_sup_left)).toRingHom
  let g := (inclusion (show E ≤ F from le_sup_right)).toRingHom
  obtain ⟨a,ha,ha',ha''⟩ := hx'.map f
  obtain ⟨b,hb,hb',hb''⟩ := hy'.map g
  exact ⟨F,inferInstance,f x,g y,hx,hy,(finrank_sup_le K E).trans (Nat.mul_le_mul hd he),
    ⟨⟨a,b,ha,hb,ha',hb',ha'',hb''⟩⟩⟩

end
end ZilberPink.RatioLog
