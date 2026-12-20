import ZilberPink.SpinJointRank
import ZilberPink.SpinPointRotationEigen

/-! Comparing orbit ranks using prescribed nonzero highest vectors. -/

namespace ZilberPink.Fuchsian.SpinSquare.Joint

open Coordinates Matrix Module Function Set
noncomputable section
local notation "ι" => algebraMap ℚ ℂ

variable {a b : Fin 3 → ℤ} {Q S : Square 3 ℚ} {B C : Mat 3}

theorem rank_one_iff_ray (hB : Polarized 0 a Q B) (hC : Polarized 0 b S C)
    (hs : Shape a) (ht : Shape b) (hb : rank hB = 1) (hc : rank hC = 1)
    {v u : Vec 3} (hv : v ∈ piece a B 1) (hn : v ≠ 0) (hu : u ∈ piece b C 1) (hm : u ≠ 0) :
    rank (hB.block hC) = 1 ↔ ∃ e : RationalChange 3, Cross.Similarity Q S e ∧
      ∃ c : ℂ, e.l.mulVec v = c • u := by
  constructor
  · intro h
    obtain ⟨e,he,hp⟩ := (rank_one_iff hB hC hs ht hb hc).mp h
    obtain ⟨J⟩ := Rotation.exists_indices hC ht
    refine ⟨e,he,J.grade_high hC.basis hm hu ?_⟩
    have hx : e.l.mulVec v ∈ piece b C 1 := hp ▸ mem_image_of_mem _ hv
    simpa only [mul_one,sub_zero,Int.cast_ofNat] using grade_piece 0 hC.basis hx
  rintro ⟨e,he,c,hh⟩
  exact (rank_of_ray hB hC hs ht he hn hv (hh.symm ▸ FiniteMonodromy.columns_smul hu c)).trans hb

end
end ZilberPink.Fuchsian.SpinSquare.Joint
