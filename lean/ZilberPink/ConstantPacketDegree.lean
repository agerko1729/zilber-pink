import ZilberPink.ConstantPacketIndex

/-!
# Index of the constant-field stabilizer

If the extra field contains the Gaussian field,
the relevant index is its relative degree.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

open Separation

variable (E : CoeffField) [NumberField E]

theorem fixedAut_relative (h : Gaussian.field ≤ E) :
    (fixedAut E).index * Module.finrank ℚ Gaussian.field = Module.finrank ℚ E := by
  let H := fixedAut E
  let τ := (IntermediateField.inclusion h).toRingHom
  let X := {σ : E →+* ℂ // σ.comp τ = algebraMap Gaussian.field ℂ}
  let φ (a : gaussianAut) := a.val.toRingHom.comp (algebraMap E ℂ)
  have he (a b : gaussianAut) : φ a = φ b ↔ (a : gaussianAut ⧸ H) = b := by
    rw [QuotientGroup.eq]
    constructor
    · intro he z
      change a.val.symm (b.val (z:ℂ)) = z
      exact a.val.symm_apply_eq.mpr (DFunLike.congr_fun he z).symm
    intro ha
    apply RingHom.ext
    intro z
    exact (a.val.symm_apply_eq.mp (ha z)).symm
  have hf (a : gaussianAut) : (φ a).comp τ = algebraMap Gaussian.field ℂ :=
    fixes_gaussian _ a.property
  let f : gaussianAut ⧸ H → X := fun a => ⟨φ a.out,hf _⟩
  have hi : Function.Injective f := by
    intro a b h'
    rw [← Quotient.out_eq a,← Quotient.out_eq b]
    exact (he _ _).mp (congrArg Subtype.val h')
  have hs : Function.Surjective f := by
    rintro ⟨σ,hσ⟩
    obtain ⟨v,hv⟩ := FrameConjugate.exists_extension E σ
    let i : Gaussian.field := ⟨Complex.I,IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
    have hI : v Complex.I = Complex.I := (hv (τ i)).trans (DFunLike.congr_fun hσ i)
    let a : gaussianAut := ⟨v,hI⟩
    refine ⟨a,Subtype.ext ?_⟩
    exact ((he _ a).mpr (Quotient.out_eq _)).trans (RingHom.ext hv)
  change Nat.card (gaussianAut ⧸ H) * _ = _
  rw [Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)]
  unfold X τ
  rw [count_embedding,Nat.card_eq_fintype_card,NumberField.Embeddings.card]

theorem exists_degree {B : ℝ} (hB : 1 ≤ B) (hE : (Module.finrank ℚ E:ℝ) ≤ B) :
    ∃ m : ℕ, 2*B ≤ m ∧ (m:ℝ) ≤ 10*B ∧ (m+2).Coprime (fixedAut E).index := by
  let n := (fixedAut E).index
  obtain ⟨hn,h₁⟩ := fixedAut_index E
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have h₁' : (n:ℝ) ≤ B := (Nat.cast_le.mpr h₁).trans hE
  let k := ⌈4*B/n⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have ha : 4*B ≤ (k:ℝ)*n := (div_le_iff₀ hn').mp (Nat.le_ceil _)
  have hb : ((k:ℝ)-1)*n ≤ 4*B := (le_div_iff₀ hn').mp
    (by linarith [Nat.ceil_lt_add_one (show 0 ≤ 4*B/n by positivity)])
  have hc : 0 < k*n := Nat.mul_pos hk hn
  refine ⟨k*n-1,?_,?_,?_⟩
  · rw [Nat.cast_sub hc,Nat.cast_mul,Nat.cast_one]
    linarith
  · rw [Nat.cast_sub hc,Nat.cast_mul,Nat.cast_one]
    linarith
  rw [show k*n-1+2 = 1+k*n by omega]
  exact (Nat.coprime_add_mul_right_left _ _ _).mpr (Nat.coprime_one_left n)

end
end ZilberPink.Precision.LineApprox
