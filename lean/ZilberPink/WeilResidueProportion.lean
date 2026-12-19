import ZilberPink.WeilResidueTests

/-!
# A positive proportion test for the arithmetic trace orbit

The denominator counts distinct translated traces reduced
at a given precision. Each short word may use its own
member of a finite comparison set. The test need only hold
on an unbounded set of precisions.
-/

namespace ZilberPink.Trace.ShortWords

open Function Set Filter Arithmetic
noncomputable section

variable {G Γ : Type} [Group G] [Group Γ] {r : ℕ} (ρ : G →* Matrix (Fin r) (Fin r) ℤ)
    (α : Γ →* MulAut (Completion G)) (hc : ∀ g, Continuous (α g)) {S : Set G}
    (hg : Submonoid.closure S = ⊤) (hS : S.Finite) {D : Set (G → ℤ)}

def Proportion (S : Set G) (D : Set (G → ℤ)) : Prop :=
  ∃ c : ℕ, ∃ᶠ m in atTop, (reducedConjugates ρ α m).ncard ≤ c * (matched ρ α S D m).ncard

include hc hg hS in
theorem finite_of_proportion (hD : D.Finite) (h : Proportion ρ α S D) :
    (traceOrbit α (matrixTrace (dyadic ρ))).Finite := by
  rw [finite_matrixOrbit_iff]
  obtain ⟨c,hc'⟩ := h
  refine finite_of_frequent_bound (conjugates ρ α) (N := c * Nat.card (Energy.tests S (2*r^2) → D)) ?_
  refine hc'.mono fun m hm => ⟨finite_reducedConjugates ρ α hc hg hS m,?_⟩
  exact hm.trans (Nat.mul_le_mul_left c (matched_bound ρ α hc hg hS hD m))

theorem identity_matched (hρ : (fun a => (ρ a).trace) ∈ D) (m : ℕ) :
    reduction m (dyadicCharacter ρ) ∈ matched ρ α S D m := by
  refine ⟨⟨_,⟨1,?_⟩,rfl⟩,fun a _ => ⟨_,hρ,?_⟩⟩
  · change dyadicCharacter ρ ∘ α (1:Γ)⁻¹ = _
    rw [inv_one,map_one]
    rfl
  simp only [reduction,comp_apply,dyadicCharacter_eta,map_intCast]

theorem proportion_of_finite (hρ : (fun a => (ρ a).trace) ∈ D)
    (h : (traceOrbit α (matrixTrace (dyadic ρ))).Finite) : Proportion ρ α S D := by
  have hf : (conjugates ρ α).Finite := (finite_matrixOrbit_iff ρ α).mp h
  refine ⟨(conjugates ρ α).ncard,Eventually.frequently (Eventually.of_forall fun m => ?_)⟩
  have hsub : matched ρ α S D m ⊆ reducedConjugates ρ α m := fun _ hx => hx.1
  have hp := (ncard_pos ((hf.image (reduction m)).subset hsub)).mpr ⟨_,identity_matched ρ α hρ m⟩
  exact (ncard_image_le hf).trans (Nat.le_mul_of_pos_right _ hp)

include hc hg hS in
theorem finite_iff_proportion (hD : D.Finite) (hρ : (fun a => (ρ a).trace) ∈ D) :
    (traceOrbit α (matrixTrace (dyadic ρ))).Finite ↔ Proportion ρ α S D :=
  ⟨proportion_of_finite ρ α hρ,finite_of_proportion ρ α hc hg hS hD⟩

end
end ZilberPink.Trace.ShortWords
