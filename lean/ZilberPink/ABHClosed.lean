import ZilberPink.AAWScale

/-!
# Finitely many arithmetic optima control limits in the classical topology

Optimize first among arithmetic subvarieties of the input.
If these relative optima are finite, their union below any
defect threshold is Zariski closed. This contains every
classical limit at that threshold.
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} (M : ProjectiveModel X n)

/-- Test optimality relative to arithmetic competitors only. -/
def ProjectiveModel.arithmeticInside (A : Set X) : Set (Subvariety X) :=
  {Z | (Z : Set X) ⊆ A ∧ Chow.DefinedOverAlgebraics M.chow (Z : Set X)}

namespace Variation

variable [IrreducibleSpace X] {M} (V : Variation M r) {A : Set X} {Z : Subvariety X}

theorem exists_arithmetic_optimum (h : Z ∈ M.arithmeticInside A) :
    ∃ Y ∈ optima V.data.e (M.arithmeticInside A), Z ≤ Y ∧ V.data.e Y ≤ V.data.e Z := by
  have inc := sdim_strictMono (M.height_lt_top (whole X))
  exact exists_optimal_above sdim V.data.e _ (sdim (whole X))
    (fun _ _ => inc.monotone (le_whole _)) (fun _ _ _ _ hh => inc hh) h

theorem arithmetic_dominates_of_limits (hf : (optima V.data.e (M.arithmeticInside A)).Finite)
    (hl : ∀ x ∈ (Z : Set X), M.point x ∈ closure {t | ∃ Y ∈ M.arithmeticInside A,
      M.value t ∈ (Y : Set X) ∧ V.data.e Y ≤ V.data.e Z}) :
    ∃ Y ∈ optima V.data.e (M.arithmeticInside A), Z ≤ Y ∧ V.data.e Y ≤ V.data.e Z := by
  classical
  let S := {Y ∈ optima V.data.e (M.arithmeticInside A) | V.data.e Y ≤ V.data.e Z}
  let T := (fun Y : Subvariety X => (Y : Set X)) '' S
  have hs : S.Finite := hf.subset fun _ h => h.1
  have ht : T.Finite := hs.image _
  have hc : ∀ B ∈ T, IsClosed B := by rintro _ ⟨Y,_,rfl⟩; exact Y.isClosed
  have hclosed : IsClosed (⋃₀ T) := by
    rw [sUnion_eq_biUnion]
    exact ht.isClosed_biUnion hc
  have hsub : (Z : Set X) ⊆ ⋃₀ T := by
    intro x hx
    change M.point x ∈ M.value ⁻¹' ⋃₀ T
    apply closure_minimal _ (hclosed.preimage M.continuous_value) (hl x hx)
    rintro t ⟨W,hw,ht,hz⟩
    obtain ⟨Y,hy,hwy,he⟩ := V.exists_arithmetic_optimum hw
    exact ⟨(Y : Set X),⟨Y,⟨hy,he.trans hz⟩,rfl⟩,hwy ht⟩
  rw [← ht.coe_toFinset] at hsub
  obtain ⟨B,hB,hz⟩ := isIrreducible_iff_sUnion_isClosed.mp Z.isIrreducible ht.toFinset
    (fun B h => hc B (ht.mem_toFinset.mp h)) hsub
  obtain ⟨Y,hy,rfl⟩ := ht.mem_toFinset.mp hB
  exact ⟨Y,hy.1,hz,hy.2⟩

theorem optima_eq_arithmetic_of_dominates
    (h : ∀ Z ∈ inside A, ∃ Y ∈ M.arithmeticInside A, Z ≤ Y ∧ V.data.e Y ≤ V.data.e Z) :
    optima V.data.e (inside A) = optima V.data.e (M.arithmeticInside A) := by
  ext Z
  constructor
  · intro hz
    obtain ⟨Y,hy,hzy,he⟩ := h Z hz.1
    have heq : Z = Y := by
      by_contra hn
      exact (hz.2 Y hy.1 (lt_of_le_of_ne hzy hn)).not_ge he
    exact ⟨heq.symm ▸ hy,fun Y hy => hz.2 Y hy.1⟩
  intro hz
  refine ⟨hz.1.1,fun W hw hzw => ?_⟩
  obtain ⟨Y,hy,hwy,he⟩ := h W hw
  exact (hz.2 Y hy (hzw.trans_le hwy)).trans_le he

end Variation
end ZilberPink.Coordinates
