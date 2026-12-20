import ZilberPink.SpinJointLines
import ZilberPink.ComparisonMovingQuotient

/-! Two ternary rank-one factors contribute independently unless their highest lines match. -/

namespace ZilberPink.Fuchsian.SpinSquare.Joint

open Coordinates Matrix Module Function Set
noncomputable section
local notation "ι" => algebraMap ℚ ℂ

open HodgeSum
variable {a b : Fin 3 → ℤ} {Q S : Square 3 ℚ} {B C : Mat 3}

def Match (a : Fin 3 → ℤ) (Q : Square 3 ℚ) (B : Mat 3) (b : Fin 3 → ℤ) (S : Square 3 ℚ) (C : Mat 3) : Prop :=
  ∃ e : RationalChange 3, Cross.Similarity Q S e ∧ e.l.mulVec '' piece a B 1 = piece b C 1

variable (hB : Polarized 0 a Q B) (hC : Polarized 0 b S C)

theorem axis_zero_of_compatible {e : RationalChange 3} (he : (MTQuotient.ofChange e).Compatible 0 a B b C) :
    axis hB hC = ⊥ := by
  let A := projLeft 3 3
  let D := projRight 3 3
  have hA : A.Compatible 0 (Fin.append a b) (block B C) a B := by
    intro z _
    rw [torus_block _ _ _ hB.basis hC.basis]
    exact project_left _ _
  have hD : D.Compatible 0 (Fin.append a b) (block B C) b C := by
    intro z _
    rw [torus_block _ _ _ hB.basis hC.basis]
    exact project_right _ _
  let K := ((LinearMap.mulLeft ℂ e.l).comp A.l - (LinearMap.mulRight ℂ e.l).comp D.l).ker
  have hd := (hB.block hC).basis
  have hk : pointGroup 0 (Fin.append a b) (block B C) ⊆ K := by
    intro X hx
    rw [eq_block_of_respects (hA.respects_pointGroup hd hx) (hD.respects_pointGroup hd hx)] at hx
    change e.l * A.l X - D.l X * e.l = 0
    exact sub_eq_zero.mpr (he.intertwines_joint_group hB.basis hC.basis hx)
  apply bot_unique
  intro T hT
  have hm := lie_subset_submodule hk ((mem_axis hB hC T).mp hT)
  change e.l * (projLeft 3 3).l (block 0 T) - (projRight 3 3).l (block 0 T) * e.l = 0 at hm
  rw [(projLeft 3 3).l_eq (project_left _ _),(projRight 3 3).l_eq (project_right _ _),mul_zero,zero_sub,
    neg_eq_zero] at hm
  change T = 0
  rw [←mul_one T,←e.lv,←mul_assoc,hm,zero_mul]

theorem rank_of_ray (hs : Shape a) (ht : Shape b) {e : RationalChange 3} (he : Cross.Similarity Q S e)
    {v : Vec 3} (hn : v ≠ 0) (hv : v ∈ piece a B 1) (hw : e.l.mulVec v ∈ piece b C 1) :
    rank (hB.block hC) = rank hB := by
  have hh : (MTQuotient.ofChange e).Compatible 0 a B b C := by
    intro z _
    change e.l * torusOperator 0 a B z = torusOperator 0 b C z * e.l
    rw [←he.torus hB hC hs ht hn hv hw,RationalChange.act,mul_assoc,e.vl,mul_one]
  have hi := increment hB hC
  rw [axis_zero_of_compatible hB hC hh,Filtered.rank_eq_zero_of_le bot_le] at hi
  exact sub_eq_zero.mp hi

theorem rank_of_match (hs : Shape a) (ht : Shape b) (hm : Match a Q B b S C) :
    rank (hB.block hC) = rank hB := by
  obtain ⟨e,he,hp⟩ := hm
  obtain ⟨v,hv,hn⟩ := exists_high hB hs
  exact rank_of_ray hB hC hs ht he hn hv (hp ▸ mem_image_of_mem _ hv)

theorem rank_one_iff (hs : Shape a) (ht : Shape b) (hb : rank hB = 1) (hc : rank hC = 1) :
    rank (hB.block hC) = 1 ↔ Match a Q B b S C := by
  refine ⟨fun h => ?_,fun h => (rank_of_match hB hC hs ht h).trans hb⟩
  obtain ⟨hd,e,_,he,hp⟩ := exists_similitude hB hC hs hb hc h
  exact ⟨e,⟨_,Rat.cast_ne_zero.mpr hd.ne',he⟩,hp 1⟩

theorem rank_two_iff (hs : Shape a) (ht : Shape b) (hb : rank hB = 1) (hc : rank hC = 1) :
    rank (hB.block hC) = 2 ↔ ¬Match a Q B b S C := by
  rw [←rank_one_iff hB hC hs ht hb hc]
  have hh := bounds hB hC
  omega

theorem rank_one_iff_isom {C : Mat 3} (hC : Polarized 0 b Q C) (hs : Shape a) (ht : Shape b)
    (hb : rank hB = 1) (hc : rank hC = 1) :
    rank (hB.block hC) = 1 ↔
      ∃ e : RationalChange 3, Isom Q e ∧ e.l.det = 1 ∧ e.l.mulVec '' piece a B 1 = piece b C 1 := by
  constructor
  · intro h
    obtain ⟨_,e,hd,he,hp⟩ := exists_similitude hB hC hs hb hc h
    simp only [div_self hB.nondegenerate,Rat.cast_one,one_mul] at hd he
    exact ⟨e,he,hd,hp 1⟩
  rintro ⟨e,he,_,hp⟩
  exact (rank_one_iff hB hC hs ht hb hc).mpr ⟨e,⟨1,one_ne_zero,fun u v => by rw [he u v,one_mul]⟩,hp⟩

end
end ZilberPink.Fuchsian.SpinSquare.Joint
