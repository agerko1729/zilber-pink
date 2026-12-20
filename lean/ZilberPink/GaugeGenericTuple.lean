import ZilberPink.GaugeGenericAvoid

/-!
# Two tuples with the same algebraic relations are jointly conjugate
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace GaugeDescent

open MvPolynomial
variable {I : Type} [Fintype I]

abbrev Numbers := algebraicClosure ℚ ℂ
abbrev Equation (I : Type) := MvPolynomial I Numbers
def value (x : I → ℂ) (q : Equation I) := eval₂ (algebraMap Numbers ℂ) x q

theorem countable_equations : Countable (Equation I) := by
  open Cardinal in
    letI : Countable Numbers := ((Algebraic.countable ℚ ℂ).mono
      (show (Numbers : Set ℂ) ⊆ {x | IsAlgebraic ℚ x} from fun _ h => mem_algebraicClosure_iff.mp h)).to_subtype
    exact mk_le_aleph0_iff.mp
      (MvPolynomial.cardinalMk_le_max.trans (max_le (max_le mk_le_aleph0 mk_le_aleph0) le_rfl))

omit [Fintype I] in
theorem value_act (x : I → ℂ) (q : Equation I) (σ : ArithmeticAut) : value (σ ∘ x) q = σ (value x q) := by
  have h : σ.toRingHom.comp (algebraMap Numbers ℂ) = algebraMap Numbers ℂ := RingHom.ext fun z => σ.commutes z
  change _ = σ.toRingHom (eval₂ _ _ _)
  rw [eval₂_comp_left,h]
  rfl

theorem exists_act {u v : I → ℂ} (h : ∀ q, value u q = 0 ↔ value v q = 0) :
    ∃ σ : ArithmeticAut, σ ∘ u = v := by
  let e := Fintype.equivFin I
  have hh (q : Equation (Fin (Fintype.card I))) : value (u ∘ e.symm) q = 0 ↔ value (v ∘ e.symm) q = 0 := by
    simpa only [value,eval₂_rename] using h (rename e.symm q)
  obtain ⟨σ,he⟩ := Specialization.exists_arithmeticAut (fun q => (hh q).mp) (fun q => (hh q).mpr)
  exact ⟨σ,funext fun i => by simpa only [comp_apply,Equiv.symm_apply_apply] using congrFun he (e i)⟩

/-- No additional algebraic relation holds between the two tuples
beyond those holding on the product of their arithmetic orbits. -/
def Independent (x : I → ℂ) (σ τ : ArithmeticAut) :=
  ∀ q, value (Sum.elim (σ ∘ x) (τ ∘ x)) q = 0 →
    ∀ ρ κ : ArithmeticAut, value (Sum.elim (ρ ∘ x) (κ ∘ x)) q = 0

theorem Independent.transfer {x : I → ℂ} {σ τ ρ κ : ArithmeticAut} (h : Independent x σ τ)
    (k : Independent x ρ κ) : ∃ η : ArithmeticAut, η ∘ σ ∘ x = ρ ∘ x ∧ η ∘ τ ∘ x = κ ∘ x := by
  obtain ⟨η,hη⟩ := exists_act (fun q => ⟨fun hq => h q hq ρ κ,fun hq => k q hq σ τ⟩)
  exact ⟨η,funext fun i => congrFun hη (Sum.inl i),funext fun i => congrFun hη (Sum.inr i)⟩

end GaugeDescent
end
end ZilberPink.Coordinates
