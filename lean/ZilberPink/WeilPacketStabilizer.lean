import ZilberPink.WeilResidueTests

/-!
# The open subgroup fixing the reduced trace

The subgroup fixes the character only. It need not fix a
matrix representation, basis or normalized state.
-/

namespace ZilberPink.Trace.ShortWords

open Set Function
noncomputable section

variable {G Γ : Type} [Group G] [Group Γ] {r : ℕ} (ρ : G →* Matrix (Fin r) (Fin r) ℤ)
    (α : Γ →* MulAut (Completion G)) (m : ℕ)

def translated (g : Γ) : Completion G → ZMod (2^m) := reduction m (dyadicCharacter ρ ∘ α g⁻¹)

theorem range_translated : range (translated ρ α m) = reducedConjugates ρ α m := by
  rw [reducedConjugates,conjugates,← range_comp]
  rfl

theorem translated_mul (g h : Γ) : translated ρ α m (g*h) = translated ρ α m h ∘ α g⁻¹ := by
  rw [translated,mul_inv_rev,map_mul]
  rfl

theorem translated_mul_eq {g h : Γ} (k : Γ) (he : translated ρ α m g = translated ρ α m h) :
    translated ρ α m (k*g) = translated ρ α m (k*h) := by
  rw [translated_mul,translated_mul,he]

def stabilizer : Subgroup Γ where
  carrier := {g | translated ρ α m g = translated ρ α m 1}
  one_mem' := rfl
  mul_mem' := by
    intro g h hg hh
    exact ((translated_mul_eq ρ α m g hh).trans (congrArg _ (mul_one g))).trans hg
  inv_mem' := by
    intro g hg
    change translated ρ α m g⁻¹ = translated ρ α m 1
    simpa only [inv_mul_cancel,mul_one] using (translated_mul_eq ρ α m g⁻¹ hg).symm

theorem translated_eq_iff (g h : Γ) : translated ρ α m g = translated ρ α m h ↔
    g⁻¹*h ∈ stabilizer ρ α m := by
  change _ ↔ translated ρ α m (g⁻¹*h) = translated ρ α m 1
  constructor
  · intro he
    simpa only [inv_mul_cancel] using (translated_mul_eq ρ α m g⁻¹ he).symm
  intro he
  simpa only [mul_inv_cancel_left,mul_one] using (translated_mul_eq ρ α m g he).symm

variable [TopologicalSpace Γ] [IsTopologicalGroup Γ]

theorem isOpen_stabilizer (hc : ∀ g, Continuous (α g)) (hα : ∀ y, Continuous (fun g => α g y))
    {S : Set G} (hg : Submonoid.closure S = ⊤) (hS : S.Finite) : IsOpen (stabilizer ρ α m : Set Γ) := by
  let W := Energy.tests S (2*r^2)
  haveI : Finite W := (Energy.finite_tests hS _).to_subtype
  let f := readWords S r m ∘ translated ρ α m
  have hf : Continuous f := continuous_pi fun i => (Energy.Characters.continuous_reduction m).comp
    ((dyadicCharacter_continuous ρ).comp ((hα (eta G i.val)).comp continuous_inv))
  have he : (stabilizer ρ α m : Set Γ) = f ⁻¹' {f 1} := by
    ext g
    change translated ρ α m g = translated ρ α m 1 ↔ f g = f 1
    have ht (k) : translated ρ α m k ∈ reducedConjugates ρ α m :=
      range_translated ρ α m ▸ mem_range_self k
    exact ⟨congrArg (readWords S r m),readWords_injOn ρ α hc hg m (ht g) (ht 1)⟩
  rw [he]
  exact (isOpen_discrete _).preimage hf

end
end ZilberPink.Trace.ShortWords
