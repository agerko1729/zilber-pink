import ZilberPink.CMClassFinite
import ZilberPink.LegendreModularFiber
import ZilberPink.LegendreExceptions

/-!
# Finite sets of Legendre parameters of a given primitive discriminant
-/

namespace ZilberPink.Legendre

open Set
noncomputable section

def parameterPoints (m : ℕ) : Set ℂ :=
  {x | x ∈ exceptional ∧ (Patch.pick x).value x ∈ CM.primitivePoints m}

theorem exists_parameterPoints {x : ℂ} (hx : x ∈ exceptional) :
    ∃ m, 0 < m ∧ x ∈ parameterPoints m := by
  obtain ⟨m,hp,h⟩ := CM.exists_primitivePoints ((Patch.pick x).positive_value (Patch.covers hx.1 hx.2.1)) hx.2.2
  exact ⟨m,hp,hx,h⟩

theorem parameterPoints_pos {x : ℂ} {m : ℕ} (hx : x ∈ parameterPoints m) : 0 < m := by
  obtain ⟨a,b,c,h,_⟩ := hx.2
  exact h.m_pos

theorem parameterPoints_patch {x : ℂ} {i : Patch} {m : ℕ} (hx : x ∈ parameterPoints m)
    (hi : x ∈ i.region) : i.value x ∈ CM.Points m := by
  let j := Patch.pick x
  have hj : x ∈ j.region := Patch.covers hx.1.1 hx.1.2.1
  let g := Patch.transition i j x
  have hd : 0 < (g : CM.MatZ).det := by rw [g.property]; exact zero_lt_one
  have he : CM.frac g (j.value x) = i.value x :=
    (div_eq_iff (CM.row_ne hd (j.positive_value hj))).mpr (Patch.mobius hi hj)
  rw [← he]
  exact CM.points_frac (CM.primitivePoints_subset m hx.2) g

theorem finite_jInvariant_fiber (v : ℂ) : {y | y ≠ 0 ∧ y ≠ 1 ∧ jInvariant y = v}.Finite := by
  obtain ⟨x,hx,hx',he⟩ := exists_jInvariant v
  have hf : ({x,S x,T x,S (T x),T (S x),S (T (S x))} : Set ℂ).Finite := by simp
  refine hf.subset ?_
  rintro y ⟨hy,hy',he'⟩
  exact jInvariant_fiber hx hx' hy hy' (he'.trans he.symm)

theorem finite_parameters (m : ℕ) : (parameterPoints m).Finite := by
  refine ((Delta.modular_J.finite_points m).biUnion (fun v _ => finite_jInvariant_fiber (v+768))).subset ?_
  intro x hx
  let i := Patch.pick x
  have hi : x ∈ i.region := Patch.covers hx.1.1 hx.1.2.1
  exact mem_iUnion₂.mpr ⟨Delta.J (i.value x),⟨i.value x,parameterPoints_patch hx hi,rfl⟩,
    hx.1.1,hx.1.2.1,(Delta.J_patch i hi).symm⟩

end
end ZilberPink.Legendre
