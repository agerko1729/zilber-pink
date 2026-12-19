import ZilberPink.AZClosure
import ZilberPink.ATMatrixSpan

/-!
# The two-sided action and the fiber product

The full product acts on the matrix span when the extension
lands in the polynomial closure. The subgroup of pairs with
the same image in the quotient permutes the geometric matrices.
-/

namespace ZilberPink.Arithmetic

open Set

variable {Γ K : Type*} [Group Γ] (N : Subgroup Γ) [N.Normal]

def fiberPair : Subgroup (Γ × Γ) where
  carrier := {g | QuotientGroup.mk' N g.1 = QuotientGroup.mk' N g.2}
  one_mem' := rfl
  mul_mem' {g h} hg hh := by
    change QuotientGroup.mk' N (g.1 * h.1) = QuotientGroup.mk' N (g.2 * h.2)
    rw [map_mul, map_mul, hg, hh]
  inv_mem' {g} hg := by
    change QuotientGroup.mk' N g.1⁻¹ = QuotientGroup.mk' N g.2⁻¹
    rw [map_inv, map_inv, hg]

def fiberDiagonal (g : Γ) : fiberPair N := ⟨(g,g),rfl⟩

def fiberGeometric (a b : N) : fiberPair N :=
  ⟨(a,b), (QuotientGroup.eq_one_iff _).mpr a.property |>.trans ((QuotientGroup.eq_one_iff _).mpr b.property).symm⟩

theorem fiberPair_mem (g : fiberPair N) (a : N) : g.val.2 * a.val * g.val.1⁻¹ ∈ N := by
  have h : QuotientGroup.mk' N a = 1 := (QuotientGroup.eq_one_iff _).mpr a.property
  apply (QuotientGroup.eq_one_iff _).mp
  change QuotientGroup.mk' N (g.val.2 * a.val * g.val.1⁻¹) = 1
  rw [map_mul, map_mul, h, map_inv, g.property, mul_one, mul_inv_cancel]

variable {N} [Field K] {r : ℕ} (σ : N →* Square K r) (ρ : Γ →* Square K r)
    (hz : ∀ g, InClosure K (range σ) (ρ g))

noncomputable def closedRep : Γ →* matrixSpan σ where
  toFun g := ⟨ρ g, by
    change ρ g ∈ (matrixSpan σ).toSubmodule
    rw [matrixSpan_eq]
    exact closure_mem_span (hz g)⟩
  map_one' := Subtype.ext (map_one ρ)
  map_mul' _ _ := Subtype.ext (map_mul ρ _ _)

noncomputable def twoSided : Γ × Γ →* Module.End K (matrixSpan σ) where
  toFun g := (LinearMap.mulRight K (closedRep σ ρ hz g.1⁻¹)).comp (LinearMap.mulLeft K (closedRep σ ρ hz g.2))
  map_one' := by
    apply LinearMap.ext
    intro x
    change closedRep σ ρ hz 1 * x * closedRep σ ρ hz 1⁻¹ = x
    rw [inv_one, map_one, one_mul, mul_one]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    let T := closedRep σ ρ hz
    change T (g.2 * h.2) * x * T (g.1 * h.1)⁻¹ = T g.2 * (T h.2 * x * T h.1⁻¹) * T g.1⁻¹
    simp only [mul_inv_rev, map_mul, mul_assoc]

omit [N.Normal] in
theorem twoSided_apply (g : Γ × Γ) (T : matrixSpan σ) :
    (twoSided σ ρ hz g T).val = ρ g.2 * T.val * ρ g.1⁻¹ := rfl

omit [N.Normal] in
theorem twoSided_diagonal (g : Γ) : twoSided σ ρ hz (g,g) 1 = 1 := by
  apply Subtype.ext
  change ρ g * 1 * ρ g⁻¹ = 1
  rw [mul_one, ← map_mul, mul_inv_cancel, map_one]

theorem twoSided_geometric (hr : ∀ a : N, ρ a = σ a) (g : fiberPair N) (a : N) :
    twoSided σ ρ hz g.val (matrixSpanRep σ a) =
      matrixSpanRep σ ⟨g.val.2 * a.val * g.val.1⁻¹, fiberPair_mem N g a⟩ := by
  apply Subtype.ext
  change ρ g.val.2 * σ a * ρ g.val.1⁻¹ = σ _
  rw [← hr, ← hr, ← map_mul, ← map_mul]

end ZilberPink.Arithmetic
