import ZilberPink.PermutedSpinDefs
import ZilberPink.AVHorizontal

/-! Restrict the splitting and the polarization using a rationally split projector. -/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted.Block

open Matrix Coordinates Set Function Filter
open scoped Topology
noncomputable section

variable {r : ℕ} (L : Block r) {Q : Square r ℚ} {b : Fin r → ℤ} {B : Mat r}
    {a : Fin 3 → ℤ} {H : Mat 3}

theorem section_injective : Injective L.proj.sectionMap.mulVec :=
  (show LeftInverse L.proj.q.mulVec L.proj.sectionMap.mulVec from
    fun v => by rw [mulVec_mulVec,L.proj.right_inv,one_mulVec]).injective

theorem quotient_compatible (hp : WeightZeroMap (L.proj.sectionMap * L.proj.q) b B b B)
    (hi : WeightZeroMap L.proj.sectionMap a H b B) : WeightZeroMap L.proj.q b B a H := by
  intro t ht
  have he : L.proj.sectionMap * (L.proj.q * torusOperator 0 b B t) =
      L.proj.sectionMap * (torusOperator 0 a H t * L.proj.q) := by
    rw [←Matrix.mul_assoc,hp t ht,←Matrix.mul_assoc,←hi t ht,Matrix.mul_assoc]
  simpa only [←Matrix.mul_assoc,L.proj.right_inv,Matrix.one_mul] using
    congrArg (fun A : Mat r => L.proj.q * A) he

theorem polarized_frame (hB : Polarized 0 b Q B) (hd : H.det ≠ 0)
    (hQ : ∀ u v, pairing L.Q u v = pairing Q (L.proj.sectionMap.mulVec u) (L.proj.sectionMap.mulVec v))
    (hh : WeightZeroMap L.proj.sectionMap a H b B) : Polarized 0 a L.Q H := by
  let K := L.proj.sectionMap
  let S := Q.map (algebraMap ℚ ℂ)
  have he : L.Q.map (algebraMap ℚ ℂ) = K.transpose * S * K := by
    have ha (v u : Vec 3) : dotProduct v ((L.Q.map (algebraMap ℚ ℂ)).mulVec u) =
        dotProduct v ((K.transpose * S * K).mulVec u) := by
      rw [←pairing_eq_dotProduct,hQ,pairing_eq_dotProduct,←mulVec_mulVec,←mulVec_mulVec,
        dotProduct_mulVec v,vecMul_transpose]
    ext i j
    simpa only [mulVec_single_one,single_one_dotProduct,col_apply] using ha (Pi.single i 1) (Pi.single j 1)
  have hc : L.Q.det ≠ 0 := by
    have hk := (MTQuotient.restricted_form_unit hB L.proj.rational_section L.section_injective
      (hh _ Complex.I_ne_zero)).ne_zero
    change (K.transpose * S * K).det ≠ 0 at hk
    rw [←he] at hk
    change ((algebraMap ℚ ℂ).mapMatrix L.Q).det ≠ 0 at hk
    rwa [←RingHom.map_det,map_ne_zero] at hk
  have hs (v : Vec 3) : star (L.proj.sectionMap.mulVec v) = L.proj.sectionMap.mulVec (star v) := by
    have hj : L.proj.sectionMap.map (starRingEnd ℂ) = L.proj.sectionMap :=
      L.proj.rational_section (starRingAut (R:=ℂ))
    funext j
    simpa only [hj] using (starRingEnd ℂ).map_mulVec L.proj.sectionMap v j
  have hp := hh.piece_iff hd hB.basis L.section_injective
  refine ⟨hd,hc,?_,?_,?_,?_⟩
  · have hq : Q.transpose = Q := by ext i j; simpa using hB.parity j i
    have ht : (L.Q.map (algebraMap ℚ ℂ)).transpose = L.Q.map (algebraMap ℚ ℂ) := by
      rw [he,transpose_mul,transpose_mul,transpose_transpose,Matrix.mul_assoc]
      rw [show S.transpose = S by simp only [S,←transpose_map,hq]]
    intro i j
    have hi : (L.Q j i : ℂ) = (L.Q i j : ℂ) := congrFun (congrFun ht i) j
    have hk : L.Q j i = L.Q i j := by exact_mod_cast hi
    simpa using hk.symm
  · intro p v hv
    apply (hp _ _).mp
    rw [←hs]
    exact hB.realForm _ _ ((hp _ _).mpr hv)
  · intro p q v u hv hu hn
    rw [hQ]
    exact hB.orthogonal p q _ _ ((hp _ _).mpr hv) ((hp _ _).mpr hu) hn
  · intro p v hv hn
    rw [hQ,←hs]
    apply hB.positive p _ ((hp _ _).mpr hv)
    exact fun h => hn (L.section_injective (h.trans (mulVec_zero _).symm))

theorem exists_frame (hd : B.det ≠ 0) (hp : WeightZeroMap (L.proj.sectionMap * L.proj.q) b B b B) :
    ∃ (a : Fin 3 → ℤ) (H : Mat 3), H.det ≠ 0 ∧ WeightZeroMap L.proj.sectionMap a H b B := by
  let S := {v : Vec 3 | ∃ p, L.proj.sectionMap.mulVec v ∈ piece b B p}
  have ht : Submodule.span ℂ S = ⊤ := by
    apply top_unique
    intro v _
    have he : L.proj.q.mulVec (L.proj.sectionMap.mulVec v) = v := by
      rw [mulVec_mulVec,L.proj.right_inv,one_mulVec]
    rw [←he,←sum_hodgeComponent b hd (L.proj.sectionMap.mulVec v),mulVec_sum]
    refine Submodule.sum_mem _ fun p _ => Submodule.subset_span ⟨p,?_⟩
    rw [mulVec_mulVec]
    exact hp.maps_piece hd hd p (hodgeComponent_mem ..)
  have hn : Module.finrank ℂ (Submodule.span ℂ S) = 3 := by rw [ht,finrank_top]; simp [Vec]
  have hu := Submodule.exists_fun_fin_finrank_span_eq ℂ S
  rw [hn] at hu
  obtain ⟨v,hv,_,hi⟩ := hu
  choose a ha using hv
  let H : Mat 3 := fun i j => v j i
  have hc : H.det ≠ 0 := ((isUnit_iff_isUnit_det _).mp
    (linearIndependent_cols_iff_isUnit.mp (show LinearIndependent ℂ H.col from hi))).ne_zero
  exact ⟨a,H,hc,WeightZeroMap.of_columns hc hd ha⟩

end
end ZilberPink.Fuchsian.SpinSquare.Permuted.Block
