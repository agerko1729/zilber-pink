import ZilberPink.ACERows

/-!
# Rationality of the span through one degree

An integral presentation of the evaluation space suffices.
The original matrices need not have rational entries.
-/

namespace ZilberPink.Coordinates.Tensor

open Set DyadicOrbit.MatrixRows
noncomputable section

variable {r d H : ℕ} {G : Set (Mat r)}

private def liftSlot (s : Slot r d) : Word r d 1 := fun _ => (s,fun _ => none)

private def projectAct : Matrix (Word r d 1) (Word r d 1) ℂ →ₗ[ℂ] Square r d where
  toFun M i j := M (liftSlot i) (liftSlot j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem projectAct_rho : (projectAct (r := r) (d := d)) ∘ rho d 1 = act d := by
  funext T i j
  change rho d 1 T (liftSlot i) (liftSlot j) = _
  simp [rho,Plucker.power,Stack.block,liftSlot]

theorem hull_eq_integral_span (h : BoundedRows G d H) :
    ∃ (I : Type) (b : I → Square r d), (∀ i, FixedSpan.Integral (b i)) ∧
      Submodule.span ℂ (range b) = hull d G := by
  obtain ⟨I,A,_,he⟩ := shortAction_of_boundedRows h (show d*1 ≤ d by omega)
  let b := fun i => (A i).map (Int.castRingHom ℂ)
  refine ⟨I,projectAct ∘ b,fun i s t => ⟨A i (liftSlot s) (liftSlot t),rfl⟩,?_⟩
  rw [range_comp,← Submodule.map_span,show Submodule.span ℂ (range b) = _ from he,
    Submodule.map_span,← image_comp,projectAct_rho]
  rfl

theorem map_hull_of_rows (h : BoundedRows G d H) (σ : ℂ ≃+* ℂ)
    (X : Square r d) (hX : X ∈ hull d G) : X.map σ ∈ hull d G := by
  obtain ⟨I,b,hb,he⟩ := hull_eq_integral_span h
  rw [← he] at hX
  induction hX using Submodule.span_induction with
  | mem X hx =>
    obtain ⟨i,rfl⟩ := hx
    have hm : (b i).map σ = b i := by
      ext s t
      obtain ⟨n,hn⟩ := hb i s t
      rw [Matrix.map_apply,← hn,map_intCast]
    rw [hm,← he]
    exact Submodule.subset_span (mem_range_self i)
  | zero => simp
  | add X Y _ _ hx hy =>
    rw [Matrix.map_add σ (map_add σ)]
    exact (hull d G).add_mem hx hy
  | smul a X _ hx =>
    have hm : (a • X).map σ = σ a • X.map σ := by
      ext i j
      exact map_mul σ a (X i j)
    rw [hm]
    exact (hull d G).smul_mem _ hx

end
end ZilberPink.Coordinates.Tensor
