import ZilberPink.YXGroup
import ZilberPink.YXWeight
import ZilberPink.YHFrame

/-!
# An equivariant Hermitian form supported over a cut plane
-/

namespace ZilberPink.Energy.Hermitian.Sheet

open Filter
open scoped Topology

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {X : FlatCover F Ω} (S : Sheet X)

noncomputable def index (p : Ω) : F := by
  classical
  exact if h : X.z p ∈ S.region then (S.exists_label h).choose else 1

theorem label_index {p : Ω} (hp : X.z p ∈ S.region) : S.Label (S.index p) p := by
  rw [index, dif_pos hp]
  exact (S.exists_label hp).choose_spec

theorem index_eq (hd : RightDeck X) {p : Ω} {a : F} (ha : S.Label a p) : S.index p = a :=
  hd.free _ ((S.label_index ha.1).2.trans ha.2.symm)

theorem index_nearby (hd : RightDeck X) {p : Ω} (hp : X.z p ∈ S.region) :
    ∀ᶠ q in 𝓝 p, S.index q = S.index p :=
  (S.label_index hp).nearby.mono fun _ h => S.index_eq hd h

theorem index_deck (hd : RightDeck X) {p : Ω} (hp : X.z p ∈ S.region) (a : F) :
    S.index (X.deck a p) = S.index p * a := by
  have he : X.z (X.deck a p) = X.z p := congrArg Subtype.val (X.preserves a p)
  refine S.index_eq hd ⟨he.symm ▸ hp, ?_⟩
  rw [he, hd.mul, (S.label_index hp).2]

open Matrix
open scoped ComplexOrder Matrix.Norms.Elementwise

variable (w : Cut.Weight X.base S.region) {r : ℕ} (ρ : F →* Mat r)

noncomputable def part (p : Ω) (z : ℂ) : Mat r :=
  w.f z • ((ρ (S.index p))ᴴ * ρ (S.index p))

theorem smooth_part (p : Ω) : ContDiff ℝ 1 (S.part w ρ p) :=
  w.smooth.smul contDiff_const

theorem pos_part (p : Ω) {z : ℂ} (hz : 0 < w.f z) : (S.part w ρ p z).PosDef :=
  (Matrix.PosDef.conjTranspose_mul_self _ (Matrix.mulVec_injective_iff_isUnit.mpr
    ((Group.isUnit _).map ρ))).smul hz

theorem pos_or_zero (p : Ω) (z : ℂ) : (S.part w ρ p z).PosDef ∨ S.part w ρ p z = 0 := by
  rcases (w.nn z).eq_or_lt with he | ht
  · exact .inr (by rw [part, ← he, zero_smul])
  exact .inl (S.pos_part w ρ p ht)

theorem part_nearby (hd : RightDeck X) (p : Ω) :
    ∀ᶠ q in 𝓝 p, S.part w ρ q (X.z q) = S.part w ρ p (X.z q) := by
  by_cases h : X.z p ∈ S.region
  · filter_upwards [S.index_nearby hd h] with q hq
    rw [part, part, hq]
  have hz : Continuous X.z := continuous_subtype_val.comp X.cover.continuous
  filter_upwards [hz.continuousAt.eventually (w.off _ (X.proj p).property h)] with q hq
  rw [part, part, hq, zero_smul, zero_smul]

theorem part_deck (hd : RightDeck X) (p : Ω) (a : F) :
    S.part w ρ (X.deck a p) (X.z (X.deck a p)) = pull (ρ a) (S.part w ρ p (X.z p)) := by
  have he : X.z (X.deck a p) = X.z p := congrArg Subtype.val (X.preserves a p)
  rw [he, part, part]
  by_cases h : X.z p ∈ S.region
  · rw [S.index_deck hd h, map_mul, map_smul, pull_gram]
  have hz : w.f (X.z p) = 0 := (w.off _ (X.proj p).property h).self_of_nhds
  rw [hz, zero_smul, zero_smul, map_zero]

end ZilberPink.Energy.Hermitian.Sheet
