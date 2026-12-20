import ZilberPink.PermutedBlocksProject
import ZilberPink.PermutedBlocksTransition
import ZilberPink.PermutedIdealFrame
import ZilberPink.ACRAdjoint

/-!
# Induced rational isometries of the marked ideals
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Module Matrix Coordinates Set Function Filter
open scoped Topology
noncomputable section

open AffineLine
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r}
    {z : Space P} (D : V.MonodromySplit (smooth P) z) (J : LieIdeal ℂ (D.movingLie ℂ))

variable {D J} {K : LieIdeal ℂ (D.movingLie ℂ)} {L T : Block D.s}

theorem Supported.lands (h : Supported D J L) (u : Vec 3) :
    L.proj.sectionMap.mulVec u ∈ D.idealCoordinates J := by
  rw [←h.image]
  exact ⟨u,rfl⟩

theorem Supported.fixes (h : Supported D J L) {u : Vec D.s} (hu : u ∈ D.idealCoordinates J) :
    L.proj.sectionMap.mulVec (L.proj.q.mulVec u) = u := by
  rw [←h.image] at hu
  obtain ⟨w,rfl⟩ := hu
  change L.proj.sectionMap.mulVec (L.proj.q.mulVec (L.proj.sectionMap.mulVec w)) = _
  rw [mulVec_mulVec _ L.proj.q,L.proj.right_inv,one_mulVec]
  rfl

theorem Supported.identifies (hL : Supported D J L) (hT : Supported D K T)
    {i j x : Space P} (hi : x ∈ D.moving.variation.patch i) (hj : x ∈ D.moving.variation.patch j)
    (he : finrank ℂ (D.idealCoordinates J) = finrank ℂ (D.idealCoordinates K))
    (hf : MapsTo (D.moving.variation.transition hi hj).l.mulVec (D.idealCoordinates J) (D.idealCoordinates K)) :
    ∃ e, L.Identifies T (D.moving.variation.transition hi hj) e := by
  let R := D.moving.variation.transition hi hj
  let B := T.proj.q * R.l * L.proj.sectionMap
  have hb (u : Vec 3) : B.mulVec u = T.proj.q.mulVec (R.l.mulVec (L.proj.sectionMap.mulVec u)) := by
    simp only [B,←mulVec_mulVec]
  have ht (u : Vec 3) : T.proj.sectionMap.mulVec (B.mulVec u) = R.l.mulVec (L.proj.sectionMap.mulVec u) := by
    rw [hb]
    exact hT.fixes (hf (hL.lands u))
  have hB : Injective B.mulVec := by
    intro u v huv
    apply L.section_injective
    apply R.flatEquiv.injective
    exact (ht u).symm.trans ((congrArg T.proj.sectionMap.mulVec huv).trans (ht v))
  have hu := (Matrix.isUnit_iff_isUnit_det B).mp (Matrix.mulVec_injective_iff_isUnit.mp hB)
  have hq (σ : ℂ ≃+* ℂ) : B.map σ = B := by
    simp only [B,Matrix.map_mul,T.proj.rational_q,R.map_l_aut,L.proj.rational_section]
  have hv (σ : ℂ ≃+* ℂ) : B⁻¹.map σ = B⁻¹ := by
    have hh : B⁻¹.map σ = (B.map σ)⁻¹ := EndHodge.map_inv σ.toRingHom hu.ne_zero
    rw [hh,hq]
  let e : RationalChange 3 := ⟨B,B⁻¹,Matrix.mul_nonsing_inv _ hu,Matrix.nonsing_inv_mul _ hu,
    fun a b => rational_of_fixed (fun σ => congrFun (congrFun (hq σ) a) b),
    fun a b => rational_of_fixed (fun σ => congrFun (congrFun (hv σ) a) b)⟩
  refine ⟨e,?_,?_,fun u v => ?_⟩
  · exact Matrix.ext_iff_mulVec.mpr fun w => by
      change (R.l*L.proj.sectionMap).mulVec w = (T.proj.sectionMap*B).mulVec w
      rw [←mulVec_mulVec,←mulVec_mulVec,ht]
  · have hk := exchange D J K (transition_bracket D hi hj) he hf
    refine Matrix.ext_iff_mulVec.mpr fun w => ?_
    have hw : w ∈ D.idealCoordinates J ⊔ D.idealCoordinates J.killingCompl := by
      rw [ideal_sup_complement]; trivial
    obtain ⟨a,ha,b,hb',rfl⟩ := Submodule.mem_sup.mp hw
    have hz := hT.kills _ (hk hb')
    change T.proj.q.mulVec (R.l.mulVec b) = 0 at hz
    change (T.proj.q*R.l).mulVec (a+b) = (B*L.proj.q).mulVec (a+b)
    rw [←mulVec_mulVec,←mulVec_mulVec,mulVec_add R.l,mulVec_add T.proj.q,hz,add_zero,
      mulVec_add L.proj.q,hL.kills _ hb',add_zero,hb,hL.fixes ha]
  change pairing T.Q (B.mulVec u) (B.mulVec v) = _
  rw [hT.form i,hL.form j,ht,ht]
  exact D.moving.variation.isometry i j x hi hj _ _

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
