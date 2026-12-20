import ZilberPink.BKUAnchorSlots
import ZilberPink.BKUAnchorTuple

/-!
# The joint gain, dimension and excess only depend on the set of entries
-/

namespace ZilberPink.Coordinates.RelativeExcess

open Function Set Filter
open scoped Topology
noncomputable section

open ProjectiveModel OwnEnvelope

open ModelObj WeightedVariation
variable {B : ModelObj} {w : ℤ} (hb : B.M.StableOverAlgebraics) (W : WeightedVariation B.M w)

theorem mem_iff_slot (l : List B.X) (x : B.X) :
    x ∈ l ↔ ∃ i, origin.slot B l.length i (tuple l) = x := by
  induction l with
  | nil => exact ⟨by simp,fun ⟨i,_⟩ => i.elim0⟩
  | cons y l ih =>
    rw [List.mem_cons,ih]
    constructor
    · rintro (rfl | ⟨i,hi⟩)
      · exact ⟨0,rfl⟩
      exact ⟨i.succ,hi⟩
    rintro ⟨i,hi⟩
    revert hi
    exact Fin.cases (fun ht => Or.inl ht.symm) (fun j hj => Or.inr ⟨j,hj⟩) i

def gain (l : List B.X) :=
  (origin.joint B W l.length).V.envelopeGain (B:=origin.power B l.length)
    (origin.power_stable B origin_stable hb l.length) (ZilberPink.point (tuple l))

def dimension (l : List B.X) :=
  sdim ((origin.power_stable B origin_stable hb l.length).envelope (ZilberPink.point (tuple l)))

theorem value_eq (l : List B.X) : value hb W l = gain hb W l - dimension hb l := by
  unfold value excess gain dimension Variation.envelopeGain
  rw [Variation.source_defect_sdim,Variation.domain_point]
  omega

theorem gain_dimension_mono {l k : List B.X} (h : ∀ x ∈ k, x ∈ l) :
    gain hb W k ≤ gain hb W l ∧ dimension hb k ≤ dimension hb l := by
  let A := origin.power B l.length
  let D := origin.power B k.length
  let ha := origin.power_stable B origin_stable hb l.length
  let hd := origin.power_stable B origin_stable hb k.length
  have h' (i : Fin k.length) : ∃ j, origin.slot B l.length j (tuple l) = origin.slot B k.length i (tuple k) :=
    (mem_iff_slot l _).mp (h _ ((mem_iff_slot k _).mpr ⟨i,rfl⟩))
  choose s hs using h'
  let f := regular_select B s
  have ht : selectSlots B k.length s (tuple l) = tuple k :=
    slot_ext (B:=B) (n:=k.length) (fun i => (slot_select s i (tuple l)).trans (hs i))
  have he : f.imageClosure (ZilberPink.point (tuple l)) = ZilberPink.point (tuple k) :=
    image_point (A:=A) (B:=D) f (singleton_subset_iff.mpr ht)
  refine ⟨(origin.joint B W k.length).V.envelopeGain_le_source (A:=A) (B:=D) hd ha f
    (select_act hb s) (represents_select W s) he.le,?_⟩
  have hm := f.dimension_gain_envelope ha hd (select_act hb s) (ZilberPink.point (tuple l))
  rw [he,(origin.power B l.length).point_dim,(origin.power B k.length).point_dim,sub_zero,sub_zero] at hm
  exact hm

theorem value_eq_of_entries {l k : List B.X} (h : ∀ x, x ∈ k ↔ x ∈ l) : value hb W k = value hb W l := by
  obtain ⟨h₁,h₂⟩ := gain_dimension_mono hb W (fun x => (h x).mp)
  obtain ⟨h₃,h₄⟩ := gain_dimension_mono hb W (fun x => (h x).mpr)
  rw [value_eq,value_eq,le_antisymm h₁ h₃,le_antisymm h₂ h₄]

end
end ZilberPink.Coordinates.RelativeExcess
