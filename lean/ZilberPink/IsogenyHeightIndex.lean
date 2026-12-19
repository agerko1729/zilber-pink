import ZilberPink.IsogenyHeightRecovery
import ZilberPink.CMIndexMarking

/-!
# The least positive determinant of a period match

The index depends only on the two j-values and is invariant
under conjugation. A zero index means that no correspondence
exists. No arithmetic hypothesis is needed for these facts.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates CM
noncomputable section
open Factors HodgeSum UpperCharts Tensor PlaneGraph
variable {x y : ℂ}

/-- Least positive Hecke determinant for the two j-values, or
zero if there is no such determinant. -/
def matchIndex (x y : ℂ) : ℕ := sInf {n | 0 < n ∧ Correspondence n (jInvariant x) (jInvariant y)}

theorem matchIndex_map (σ : ℂ ≃+* ℂ) (x y : ℂ) : matchIndex (σ x) (σ y) = matchIndex x y := by
  unfold matchIndex
  congr 1
  ext n
  simp only [Set.mem_setOf_eq,← map_jInvariant]
  exact and_congr_right fun hn => correspondence_map_iff hn σ _ _

theorem BoundedMatch.related {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) {b : ℕ} (h : BoundedMatch z w b) :
    Related z w := by
  obtain ⟨N,hN,_,A,hd,h⟩ := h
  rcases h.zero_or_iso hz.ne' hw.ne' (fun i j => ⟨A i j,by simp⟩) with ha | ⟨e,he⟩
  · have hh : (Int.castRingHom ℂ).mapMatrix A = 0 := ha
    have ht : (N:ℂ) = 0 := by
      rw [← Int.cast_natCast,← hd]
      change Int.castRingHom ℂ A.det = 0
      rw [RingHom.map_det,hh,Matrix.det_fin_two]
      simp
    exact (hN.ne' (Nat.cast_eq_zero.mp ht)).elim
  exact ⟨e,he.symm ▸ h⟩

theorem exists_boundedMatch {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) (h : Related z w) :
    ∃ b, BoundedMatch z w b := by
  let P := (Decomposition.single (I:=Unit) hz).plus (Decomposition.single (I:=Unit) hw)
  let a := Fin.append label label
  let d := 2+pointBasisHeight 1 a (block (splitting z) (splitting w))
  obtain ⟨N,hN⟩ := small_match_of_height a 1
  refine ⟨d^N,hN (Nat.le_add_right ..) ((polarized hz).block (polarized hw)) ?_ P
    ((indexed_single hz).plus (indexed_single hw)) (i:=Sum.inl ()) (j:=Sum.inr ()) h⟩
  rw [pow_one]
  exact Nat.le_add_left _ _

theorem periodMatch_iff_correspondence (hx : x ∉ twice) (hy : y ∉ twice) :
    PeriodMatch x y ↔ ∃ n, 0 < n ∧ Correspondence n (jInvariant x) (jInvariant y) := by
  have hX := (Patch.pick x).positive_value (mem_pick hx)
  have hY := (Patch.pick y).positive_value (mem_pick hy)
  constructor
  · intro h
    obtain ⟨_,n,hn,_,ht⟩ := exists_boundedMatch hX hY h
    exact ⟨n,hn,(correspondence_iff_periods hn (mem_pick hx) (mem_pick hy)).mpr ht⟩
  rintro ⟨n,hn,ht⟩
  exact BoundedMatch.related hX hY ⟨n,hn,le_rfl,(correspondence_iff_periods hn (mem_pick hx) (mem_pick hy)).mp ht⟩

theorem matchIndex_spec (hx : x ∉ twice) (hy : y ∉ twice) (hm : PeriodMatch x y) :
    0 < matchIndex x y ∧ Correspondence (matchIndex x y) (jInvariant x) (jInvariant y) :=
  Nat.sInf_mem ((periodMatch_iff_correspondence hx hy).mp hm)

theorem matchIndex_pos_iff (hx : x ∉ twice) (hy : y ∉ twice) : 0 < matchIndex x y ↔ PeriodMatch x y := by
  refine ⟨fun h => ?_,fun hm => (matchIndex_spec hx hy hm).1⟩
  by_contra! hn
  have he : {n | 0 < n ∧ Correspondence n (jInvariant x) (jInvariant y)} = ∅ :=
    Set.not_nonempty_iff_eq_empty.mp (mt (periodMatch_iff_correspondence hx hy).mpr hn)
  simp [matchIndex,he] at h

theorem matchIndex_le_iff (hx : x ∉ twice) (hy : y ∉ twice) {i j : Patch} (hi : x ∈ i.region) (hj : y ∈ j.region)
    (hm : PeriodMatch x y) (b : ℕ) : matchIndex x y ≤ b ↔ BoundedMatch (i.value x) (j.value y) b := by
  constructor
  · intro h
    obtain ⟨hn,ht⟩ := matchIndex_spec hx hy hm
    exact ⟨_,hn,h,(correspondence_iff_periods hn hi hj).mp ht⟩
  rintro ⟨n,hn,hb,ht⟩
  exact (show matchIndex x y ≤ n from Nat.sInf_le ⟨hn,(correspondence_iff_periods hn hi hj).mpr ht⟩).trans hb

theorem determinantBound_iff_matchIndex : DeterminantBound ↔
    ∃ N : ℕ, ∀ {b}, 2 ≤ b → ∀ {x y : ℂ}, x ∉ twice → y ∉ twice → Cost x b → Cost y b →
      x ∉ exceptional → matchIndex x y ≤ b^N := by
  constructor
  · rintro ⟨N,h⟩
    refine ⟨N,fun {b} hb {x y} hx hy hX hY hn => ?_⟩
    by_cases hm : PeriodMatch x y
    · exact (matchIndex_le_iff hx hy (mem_pick hx) (mem_pick hy) hm _).mpr (h hb hx hy hX hY hn hm)
    have hh := mt (matchIndex_pos_iff hx hy).mp hm
    omega
  rintro ⟨N,h⟩
  exact ⟨N,fun {b} hb {x y} hx hy hX hY hn hm =>
    (matchIndex_le_iff hx hy (mem_pick hx) (mem_pick hy) hm _).mp (h hb hx hy hX hY hn)⟩

end
end ZilberPink.Legendre.IsogenyHeight
