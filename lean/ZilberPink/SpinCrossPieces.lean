import ZilberPink.SpinInnerPieces

/-! The ray test of SpinInnerPieces with independent labelings of the columns. -/

namespace ZilberPink.Fuchsian.SpinSquare.Cross

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open Rotation FiniteMonodromy
variable {a b : Fin 3 → ℤ} {Q Q' : Square 3 ℚ} {B C : Mat 3}

theorem top_subset (J : Indices a) (hB : B.det ≠ 0) {v : Vec 3} (hn : v ≠ 0)
    (hv : v ∈ piece a B 1) (hv' : v ∈ piece b C 1) : piece a B 1 ⊆ piece b C 1 := by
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

private theorem other (hB : Polarized 0 a Q B) (hC : Polarized 0 b Q' C) (hs : Shape a)
    (hf : piece a B 1 ⊆ piece b C 1) {p : ℤ} (hp : p ≠ 0) : piece a B p ⊆ piece b C p := by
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

private theorem middle (hB : Polarized 0 a Q B) (hC : Polarized 0 b Q' C)
    (hh : ∀ u v, pairing Q u v = 0 → pairing Q' u v = 0)
    (h : ∀ p ≠ 0, piece b C p ⊆ piece a B p) : piece a B 0 ⊆ piece b C 0 := by
  intro u hu
  apply (mem_columns hC.basis _ _).mpr
  intro j hj
  change b j ≠ 0 at hj
  let v := hodgeComponent b C u (b j)
  have hv : v ∈ piece b C (b j) := hodgeComponent_mem ..
  have he (i : Fin 3) (hi : b i = b j) : C⁻¹.mulVec v i = C⁻¹.mulVec u i := by
    rw [show v = C.mulVec _ from rfl,mulVec_mulVec,C.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hC.basis),
      one_mulVec,if_pos hi]
  have hz := hB.orthogonal 0 (0-b j) _ _ hu (hB.realForm _ _ (h _ hj hv)) (by omega)
  have hk : pairing Q' (u-v) (star v) = 0 := by
    apply (orthogonal_of_absent hC hv ?_).1
    intro i hi
    rw [mulVec_sub,Pi.sub_apply,he i hi,sub_self]
  rw [pairing_eq_dotProduct,sub_dotProduct,←pairing_eq_dotProduct,←pairing_eq_dotProduct,
    hh u (star v) hz,zero_sub,neg_eq_zero] at hk
  have hn : v = 0 := by
    by_contra hn
    have hx := hC.positive _ _ hv hn
    rw [hk,mul_zero,Complex.zero_re] at hx
    exact lt_irrefl _ hx
  rw [←he j rfl,hn,mulVec_zero,Pi.zero_apply]

theorem pieces_eq_top (hB : Polarized 0 a Q B) (hC : Polarized 0 b Q' C) (hs : Shape a) (ht : Shape b)
    (hh : ∀ u v, pairing Q u v = 0 ↔ pairing Q' u v = 0)
    {v : Vec 3} (hn : v ≠ 0) (hv : v ∈ piece a B 1) (hv' : v ∈ piece b C 1) (p : ℤ) :
    piece a B p = piece b C p := by
  obtain ⟨J⟩ := exists_indices hB hs
  have h (q) (hq : q ≠ 0) := other hB hC hs (top_subset J hB.basis hn hv hv') hq
  obtain ⟨K⟩ := exists_indices hC ht
  have k (q) (hq : q ≠ 0) := other hC hB ht (top_subset K hC.basis hn hv' hv) hq
  by_cases hp : p = 0
  · subst p
    exact Subset.antisymm (middle hB hC (fun u v => (hh u v).mp) k) (middle hC hB (fun u v => (hh u v).mpr) h)
  exact Subset.antisymm (h _ hp) (k _ hp)

variable {R : RationalChange 3}

def Similarity (Q Q' : Square 3 ℚ) (R : RationalChange 3) : Prop :=
  ∃ d : ℂ, d ≠ 0 ∧ ∀ u v, pairing Q' (R.l.mulVec u) (R.l.mulVec v) = d * pairing Q u v

theorem Similarity.reverse (he : Similarity Q Q' R) : Similarity Q' Q R.reverse := by
  obtain ⟨d,hd,h⟩ := he
  refine ⟨d⁻¹,inv_ne_zero hd,fun u v => ?_⟩
  change pairing Q (R.v.mulVec u) (R.v.mulVec v) = _
  rw [eq_inv_mul_iff_mul_eq₀ hd,←h,mulVec_mulVec,mulVec_mulVec,R.lv,one_mulVec,one_mulVec]

theorem Similarity.push (he : Similarity Q Q' R) :
    ∃ d : ℂ, d ≠ 0 ∧ ∀ u v, pairing Q' u v = d * pairing (R.pushPairing Q) u v := by
  obtain ⟨d,hd,h⟩ := he
  refine ⟨d,hd,fun u v => ?_⟩
  rw [R.pairing_pushPairing,←h,mulVec_mulVec,mulVec_mulVec,R.lv,one_mulVec,one_mulVec]

theorem Similarity.torus (he : Similarity Q Q' R) (hB : Polarized 0 a Q B) (hC : Polarized 0 b Q' C)
    (hs : Shape a) (ht : Shape b) {v : Vec 3} (hn : v ≠ 0)
    (hv : v ∈ piece a B 1) (hv' : R.l.mulVec v ∈ piece b C 1) (z : ℂ) :
    R.act (torusOperator 0 a B z) = torusOperator 0 b C z := by
  have hP := R.polarized_pushPairing hB
  obtain ⟨d,hd,hq⟩ := he.push
  have hz (u w) : pairing (R.pushPairing Q) u w = 0 ↔ pairing Q' u w = 0 := by
    simp only [hq,mul_eq_zero,hd,false_or]
  have hk : R.l.mulVec v ≠ 0 := by
    intro h
    have hh := congrArg R.v.mulVec h
    rw [mulVec_mulVec,R.vl,one_mulVec,mulVec_zero] at hh
    exact hn hh
  have hh (p) : R.l.mulVec '' piece a B p = piece a (R.l*B) p := (columnSpace_mul ..).symm
  have hm : R.l.mulVec v ∈ piece a (R.l*B) 1 := (hh 1) ▸ mem_image_of_mem _ hv
  exact R.act_torusOperator hB.basis hC.basis
    (fun p => (hh p).trans (pieces_eq_top hP hC hs ht hz hk hm hv' p)) z

end
end ZilberPink.Fuchsian.SpinSquare.Cross
