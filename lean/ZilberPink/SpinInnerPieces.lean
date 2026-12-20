import ZilberPink.SpinRotateConic
import ZilberPink.SpinRotateIsometry
import ZilberPink.ACAIsometry
import ZilberPink.CopyOrbit

/-!
# A polarized marking of ternary shape is determined up to its pieces by one ray
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
open Matrix Rotation FiniteMonodromy
variable {a : Fin 3 → ℤ} {Q : Square 3 ℚ} {B C : Mat 3}

theorem top_subset (J : Indices a) (hB : B.det ≠ 0) {v : Vec 3} (hn : v ≠ 0)
    (hv : v ∈ piece a B 1) (hv' : v ∈ piece a C 1) : piece a B 1 ⊆ piece a C 1 := by
  intro u hu
  obtain ⟨hi,hj,hk⟩ := J.top hB hn hv
  let c := component B J.i u / component B J.i v
  have hz := (mem_columns hB _ _).mp hu
  have he : u = c • v := by
    apply J.ext_vec hB
    · rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hi]
    · rw [map_smul,hj,smul_zero]
      exact hz J.j (by simp [J.hj])
    rw [map_smul,hk,smul_zero]
    exact hz J.k (by simp [J.hk])
  rw [he]
  exact columns_smul hv' _

private theorem other (hB : Polarized 0 a Q B) (hC : Polarized 0 a Q C) (hs : Shape a)
    (hf : piece a B 1 ⊆ piece a C 1) {p : ℤ} (hp : p ≠ 0) : piece a B p ⊆ piece a C p := by
  intro v hv
  by_cases h₁ : p = 1
  · subst p;exact hf hv
  by_cases h₂ : p = -1
  · subst p
    have ht : star v ∈ piece a B 1 := by simpa using hB.realForm _ _ hv
    simpa using hC.realForm _ _ (hf ht)
  obtain ⟨u,hu,rfl⟩ := hv
  have he : u = 0 := funext fun i => hu i (show a i ≠ p by have := hs.hi i;have := hs.lo i;omega)
  rw [he,mulVec_zero]
  exact ⟨0,fun _ _ => rfl,mulVec_zero _⟩

private theorem middle (hB : Polarized 0 a Q B) (hC : Polarized 0 a Q C)
    (h : ∀ p ≠ 0, piece a C p ⊆ piece a B p) : piece a B 0 ⊆ piece a C 0 := by
  intro u hu
  apply (mem_columns hC.basis _ _).mpr
  intro j hj
  change a j ≠ 0 at hj
  let v := hodgeComponent a C u (a j)
  have hv : v ∈ piece a C (a j) := hodgeComponent_mem ..
  have he (i : Fin 3) (hi : a i = a j) : C⁻¹.mulVec v i = C⁻¹.mulVec u i := by
    rw [show v = C.mulVec _ from rfl,mulVec_mulVec,C.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hC.basis),
      one_mulVec,if_pos hi]
  have hz := hB.orthogonal 0 (0-a j) _ _ hu (hB.realForm _ _ (h _ hj hv)) (by omega)
  have hk : pairing Q (u-v) (star v) = 0 := by
    apply (orthogonal_of_absent hC hv ?_).1
    intro i hi
    rw [mulVec_sub,Pi.sub_apply,he i hi,sub_self]
  rw [pairing_eq_dotProduct,sub_dotProduct,←pairing_eq_dotProduct,←pairing_eq_dotProduct,
    hz,zero_sub,neg_eq_zero] at hk
  have hn : v = 0 := by
    by_contra hn
    have hx := hC.positive _ _ hv hn
    rw [hk,mul_zero,Complex.zero_re] at hx
    exact lt_irrefl _ hx
  rw [←he j rfl,hn,mulVec_zero,Pi.zero_apply]

theorem pieces_eq_top (hB : Polarized 0 a Q B) (hC : Polarized 0 a Q C) (hs : Shape a)
    {v : Vec 3} (hn : v ≠ 0) (hv : v ∈ piece a B 1) (hv' : v ∈ piece a C 1) (p : ℤ) :
    piece a B p = piece a C p := by
  obtain ⟨J⟩ := exists_indices hB hs
  have h (q) (hq : q ≠ 0) := other hB hC hs (top_subset J hB.basis hn hv hv') hq
  have k (q) (hq : q ≠ 0) := other hC hB hs (top_subset J hC.basis hn hv' hv) hq
  by_cases hp : p = 0
  · subst p;exact Subset.antisymm (middle hB hC k) (middle hC hB h)
  exact Subset.antisymm (h _ hp) (k _ hp)

end
end ZilberPink.Fuchsian.SpinSquare
