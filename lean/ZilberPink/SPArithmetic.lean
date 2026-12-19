import ZilberPink.SPModel
import ZilberPink.ArithmeticModel
import ZilberPink.CompactProjective

/-!
# Projectivity and arithmetic stability under products

Both properties of the embedded image pass to the product.
The arithmetic action on pairs fixes the same scalar field.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Segre

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m : ℕ}
    (M : ProjectiveModel X n) (N : ProjectiveModel T m)

theorem projective_segre (hM : M.Projective) (hN : N.Projective) : (M.segre N).Projective := by
  let C := decomposable n m ∩ columns m M.repCone ∩ rows n N.repCone
  have hc : AlgebraicCone C := (algebraic_decomposable.inter (algebraic_columns hM)).inter (algebraic_rows hN)
  have he : (M.segre N).repCone = C := by
    ext v
    constructor
    · rintro (rfl | ⟨u,c,hc',rfl⟩)
      · refine ⟨⟨fun _ _ _ _ => rfl, mem_iInter.mpr fun _ => Or.inr rfl⟩, mem_iInter.mpr fun _ => Or.inr rfl⟩
      · refine hc.2 _ ⟨⟨tensor_decomposable _ _, ?_⟩, ?_⟩ c hc'
        · exact (mem_columns hM (M.nonzero _) (N.nonzero _)).mpr (Or.inr ⟨_, 1, one_ne_zero, (one_smul _ _).symm⟩)
        · exact (mem_rows hN (M.nonzero _) (N.nonzero _)).mpr (Or.inr ⟨_, 1, one_ne_zero, (one_smul _ _).symm⟩)
    · intro h
      by_cases hv : v = 0
      · exact Or.inl hv
      obtain ⟨x, y, hx, hy, rfl⟩ := exists_factors hv h.1.1
      obtain ⟨u, a, ha, ex⟩ := ((mem_columns hM hx hy).mp h.1.2).resolve_left hx
      obtain ⟨t, b, hb, ey⟩ := ((mem_rows hN hx hy).mp h.2).resolve_left hy
      exact Or.inr ⟨⟨u,t⟩, a*b, mul_ne_zero ha hb, (congrArg₂ tensor ex ey).trans (tensor_smul ..)⟩
  change AlgebraicCone (M.segre N).repCone
  rw [he]
  exact hc

theorem classicallyCompact_segre (hM : M.ClassicallyCompact) (hN : N.ClassicallyCompact) :
    (M.segre N).ClassicallyCompact :=
  (M.projective_segre N hM.projective hN.projective).classicallyCompact

variable (hM : M.StableOverAlgebraics) (hN : N.StableOverAlgebraics)

private theorem product_act_spec (σ : ArithmeticAut) (u : M.Product N) :
    ∃ a : ℂ, a ≠ 0 ∧ (M.segre N).rep ⟨hM.act σ u.fst, hN.act σ u.snd⟩ = a • (σ ∘ (M.segre N).rep u) := by
  obtain ⟨a, ha, ea⟩ := hM.act_spec σ u.fst
  obtain ⟨b, hb, eb⟩ := hN.act_spec σ u.snd
  refine ⟨a*b, mul_ne_zero ha hb, Segre.ext fun i j => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, segre_rep_index, ea, eb, map_mul]
  ring

include hM hN in
theorem stableOverAlgebraics_segre : (M.segre N).StableOverAlgebraics :=
  fun σ u => ⟨_, M.product_act_spec N hM hN σ u⟩

theorem act_segre (σ : ArithmeticAut) (u : M.Product N) :
    (M.stableOverAlgebraics_segre N hM hN).act σ u = ⟨hM.act σ u.fst, hN.act σ u.snd⟩ := by
  obtain ⟨a, ha, he⟩ := M.product_act_spec N hM hN σ u
  exact (M.stableOverAlgebraics_segre N hM hN).act_eq_of_rep σ u _ ha he

end ZilberPink.Coordinates.ProjectiveModel
