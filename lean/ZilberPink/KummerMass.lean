import ZilberPink.LineApproxEmbeddings
import ZilberPink.FineSample

/-!
# Embedding mass after adjoining coefficient fields

A prescribed embedding of a field of degree d
accounts for a mass of at least 1/d for every
test true on all its extensions.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

open Separation

variable {E F : CoeffField} [NumberField E] [NumberField F]

def mass (T : Set (F →+* ℂ)) : ℝ := T.ncard / (Nat.card (F →+* ℂ) : ℝ)

theorem count_embedding (h : E ≤ F) (φ : E →+* ℂ) :
    Nat.card {σ : F →+* ℂ // σ.comp (IntermediateField.inclusion h).toRingHom = φ} * Module.finrank ℚ E =
      Nat.card (F →+* ℂ) := by
  classical
  letI : Algebra E F := (IntermediateField.inclusion h).toRingHom.toAlgebra
  let g := fun σ : F →+* ℂ => σ.comp (algebraMap E F)
  let H := fun σ : E →+* ℂ => if σ = φ then (2:ℝ) else 1
  have he := prod_restrict (F:=F) H
  change (∏ σ, H (g σ)) = _ at he
  simp only [H,Finset.prod_ite_eq',Finset.mem_univ,if_true,← Finset.prod_filter,Finset.prod_const] at he
  have hc := (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective he
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Nat.card_eq_fintype_card,NumberField.Embeddings.card]
  change (Finset.univ.filter (fun σ => g σ = φ)).card * Module.finrank ℚ E = _
  rw [hc,mul_comm,Module.finrank_mul_finrank]

theorem one_le_mass (h : E ≤ F) {T : Set (F →+* ℂ)} (φ : E →+* ℂ)
    (he : ∀ σ, σ.comp (IntermediateField.inclusion h).toRingHom = φ → σ ∈ T) :
    1 ≤ Module.finrank ℚ E * mass T := by
  have hn : (0:ℝ) < Nat.card (F →+* ℂ) := by
    rw [Nat.card_eq_fintype_card,NumberField.Embeddings.card]
    exact Nat.cast_pos.mpr Module.finrank_pos
  have hl := Set.ncard_le_ncard (show {σ : F →+* ℂ | σ.comp (IntermediateField.inclusion h).toRingHom = φ} ⊆ T from he)
  have hc : Nat.card (F →+* ℂ) ≤ Module.finrank ℚ E * T.ncard := by
    rw [← count_embedding h φ,mul_comm]
    exact Nat.mul_le_mul_left _ hl
  unfold mass
  rw [← mul_div_assoc,le_div_iff₀ hn,one_mul]
  exact_mod_cast hc

def packets (F : CoeffField) (z x y : ℂ) : Set (F →+* ℂ) :=
  {σ | ∀ a : F, ((a:ℂ) = Complex.I → σ a = Complex.I) ∧ ((a:ℂ) = z → σ a = z) ∧ ((a:ℂ) = x → σ a = y)}

theorem mass_of_transport {z x y : ℂ} (hi : Complex.I ∈ E) (hz : z ∈ E) (hx : x ∈ E) (h : E ≤ F)
    {τ : ℂ ≃+* ℂ} (h₀ : τ Complex.I = Complex.I) (h₁ : τ z = z) (h₂ : τ x = y) :
    1 ≤ Module.finrank ℚ E * mass (packets F z x y) := by
  apply one_le_mass h (τ.toRingHom.comp (algebraMap E ℂ))
  intro σ he a
  have H (n : ℂ) (hn : n ∈ E) (ha : (a:ℂ) = n) : σ a = τ n := by
    let v : E := ⟨n,hn⟩
    rw [show a = IntermediateField.inclusion h v from Subtype.ext ha]
    exact DFunLike.congr_fun he v
  exact ⟨fun ha => (H _ hi ha).trans h₀,fun ha => (H _ hz ha).trans h₁,fun ha => (H _ hx ha).trans h₂⟩

end
end ZilberPink.Precision.LineApprox
