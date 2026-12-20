import ZilberPink.SpinJointAxis
import ZilberPink.TransvectionBlock
import ZilberPink.ComplexRational

/-! The joint Lie graph produces a rational map on the underlying ternary spaces. -/

namespace ZilberPink.Fuchsian.SpinSquare.Joint

open Coordinates Matrix Module Function Set
noncomputable section
local notation "ι" => algebraMap ℚ ℂ

open HodgeSum
variable {a b : Fin 3 → ℤ} {Q S : Square 3 ℚ} {B C : Mat 3}
variable (hB : Polarized 0 a Q B) (hC : Polarized 0 b S C)

def Graph (E : Mat 3) : Prop :=
  ∀ v, block (op Q v) (op S (E.mulVec v)) ∈ L (hB.block hC)

theorem exists_graph (hb : rank hB = 1) (hc : rank hC = 1) (he : axis hB hC = ⊥) :
    ∃ E, Graph hB hC E ∧ E.det ≠ 0 := by
  have hr (v : Vec 3) : ∃ u,block (op Q v) (op S u) ∈ L (hB.block hC) := by
    obtain ⟨T,hT⟩ := exists_right hB hC (op_mem hB hb v)
    have hh := (block_mem hB hC hT).2
    rw [lie_range hC hc] at hh
    obtain ⟨u,rfl⟩ := hh
    exact ⟨u,hT⟩
  choose f hf using hr
  have hu (v u : Vec 3) (h : block (op Q v) (op S u) ∈ L (hB.block hC)) : f v = u :=
    op_injective hC.form_unit (unique_right hB hC he (hf v) h)
  let g : Vec 3 →ₗ[ℂ] Vec 3 :=
    { toFun := f
      map_add' x y := by
        apply hu
        rw [map_add,map_add]
        change Transvection.blocks 3 3 ((op Q x,op S (f x))+(op Q y,op S (f y))) ∈ _
        rw [map_add]
        exact (L (hB.block hC)).add_mem (hf x) (hf y)
      map_smul' t x := by
        apply hu
        rw [map_smul,map_smul]
        change Transvection.blocks 3 3 (t • (op Q x,op S (f x))) ∈ _
        rw [map_smul]
        exact (L (hB.block hC)).smul_mem t (hf x) }
  let E := LinearMap.toMatrix' g
  have hE (v) : E.mulVec v = f v := LinearMap.toMatrix'_mulVec _ _
  refine ⟨E,fun v => by rw [hE];exact hf v,?_⟩
  apply isUnit_iff_ne_zero.mp
  apply (isUnit_iff_isUnit_det E).mp
  apply mulVec_surjective_iff_isUnit.mp
  intro u
  obtain ⟨T,hT⟩ := exists_left hB hC (op_mem hC hc u)
  have hh := (block_mem hB hC hT).1
  rw [lie_range hB hb] at hh
  obtain ⟨v,rfl⟩ := hh
  exact ⟨v,(hE v).trans (hu _ _ hT)⟩

variable {hB hC} {E : Mat 3}

theorem Graph.rational (h : Graph hB hC E) (he : axis hB hC = ⊥) (σ : ℂ ≃+* ℂ) : E.map σ = E := by
  apply Matrix.ext_iff_mulVec.mpr
  intro u
  let v := σ.symm ∘ u
  have hv : σ ∘ v = u := funext fun _ => σ.apply_symm_apply _
  have hm := block_rational hB hC (h v) σ
  rw [op_map hB.form_unit,op_map hC.form_unit,hv] at hm
  have ha := op_injective hC.form_unit (unique_right hB hC he hm (h u))
  rw [←ha,←hv]
  exact funext fun i => (σ.toRingHom.map_mulVec E v i).symm

theorem Graph.exists_change (h : Graph hB hC E) (he : axis hB hC = ⊥) (hd : E.det ≠ 0) :
    ∃ e : RationalChange 3, e.l = E := by
  have hr (i j : Fin 3) : ∃ c : ℚ, (c:ℂ) = E i j :=
    rational_of_fixed fun σ => congrArg (fun T : Mat 3 => T i j) (h.rational he σ)
  choose F hF using hr
  let A : Square 3 ℚ := F
  have heq : A.map ι = E := Matrix.ext hF
  have hn : A.det ≠ 0 := by
    intro ha
    apply hd
    rw [←heq,show (A.map ι).det = (A.det:ℂ) from ((ι).map_det A).symm,ha,Rat.cast_zero]
  exact ⟨changeOfMatrix A hn,heq⟩

theorem Graph.intertwines (h : Graph hB hC E) (he : axis hB hC = ⊥) {T U : Mat 3}
    (hm : block T U ∈ L (hB.block hC)) : E*T = U*E := by
  obtain ⟨ht,hu⟩ := block_mem hB hC hm
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [←mulVec_mulVec,←mulVec_mulVec]
  apply op_injective hC.form_unit
  apply unique_right hB hC he (h (T.mulVec v))
  rw [op_bracket hB.form_unit (lie_skew hB ht),op_bracket hC.form_unit (lie_skew hC hu),
    ←block_sub,←block_mul,←block_mul]
  exact (rational_pointGroup 0 _ _ (hB.block hC).basis).commutator_mem_lie hm (h v)

end
end ZilberPink.Fuchsian.SpinSquare.Joint
