import ZilberPink.ZEData
import ZilberPink.YXLocalMetric
import ZilberPink.ZCEnd
import ZilberPink.ZCRadial

/-!
# A consistent field of matrices on the two sectors
-/

namespace ZilberPink.Energy.Hermitian.EndSheets

open Set Matrix Filter
open scoped Topology Matrix.Norms.Elementwise ComplexOrder

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {X : FlatCover F Ω}
    {r : ℕ} {ρ : F →* Mat r} {c : ℂ} {U : Set ℂ} (D : EndSheets X c U) (P : Peripheral (ρ D.a))

noncomputable def first (p : Ω) (z : ℂ) := pull (ρ (D.S.index p)) (P.model (depth c z) 0)

noncomputable def second (p : Ω) (z : ℂ) := pull (ρ (D.T.index p)) (P.model (depth c z) (D.v z))

noncomputable def form (p : Ω) : ℂ → Mat r := by
  classical
  exact if X.z p ∈ D.S.region then D.first P p else D.second P p

variable (hd : RightDeck X) {p : Ω}

include hd in
theorem forms_agree (hs : X.z p ∈ D.S.region) (ht : X.z p ∈ D.T.region) :
    D.first P p (X.z p) = D.second P p (X.z p) := by
  have he := (D.T.label_index ht).2
  unfold first second
  rcases D.overlap _ ⟨hs, ht⟩ with ⟨h₀, h⟩ | ⟨h₁, h⟩
  · rw [h] at he
    rw [h₀, D.S.index_eq hd ⟨hs, he⟩]
  rw [h, ← hd.mul] at he
  rw [h₁, D.S.index_eq hd ⟨hs, he⟩, map_mul, P.model_one, pull_mul]

theorem form_first (hs : X.z p ∈ D.S.region) : D.form P p = D.first P p := if_pos hs

theorem form_second (hs : X.z p ∉ D.S.region) : D.form P p = D.second P p := if_neg hs

include hd

theorem form_on_second (ht : X.z p ∈ D.T.region) : D.form P p (X.z p) = D.second P p (X.z p) := by
  by_cases hs : X.z p ∈ D.S.region
  · rw [D.form_first P hs, D.forms_agree P hd hs ht]
  rw [D.form_second P hs]

theorem form_agrees (hp : X.z p ∈ U) : ∀ᶠ q in 𝓝 p, D.form P q (X.z q) = D.form P p (X.z q) := by
  have hz : Continuous X.z := continuous_subtype_val.comp X.cover.continuous
  by_cases hs : X.z p ∈ D.S.region
  · filter_upwards [hz.continuousAt.eventually (D.S.open_region.mem_nhds hs), D.S.index_nearby hd hs] with q hq hi
    rw [D.form_first P hq, D.form_first P hs, first, first, hi]
  have ht : X.z p ∈ D.T.region := (D.cover.symm ▸ hp).resolve_left hs
  filter_upwards [hz.continuousAt.eventually (D.T.open_region.mem_nhds ht), D.T.index_nearby hd ht] with q hq hi
  rw [D.form_on_second P hd hq, D.form_second P hs, second, second, hi]

theorem form_deck (hp : X.z p ∈ U) (a : F) :
    D.form P (X.deck a p) (X.z p) = pull (ρ a) (D.form P p (X.z p)) := by
  have he : X.z (X.deck a p) = X.z p := congrArg Subtype.val (X.preserves a p)
  by_cases hs : X.z p ∈ D.S.region
  · rw [D.form_first P (he.symm ▸ hs), D.form_first P hs, first, first, D.S.index_deck hd hs, map_mul, pull_mul]
  have ht : X.z p ∈ D.T.region := (D.cover.symm ▸ hp).resolve_left hs
  rw [D.form_second P (he.symm ▸ hs), D.form_second P hs, second, second, D.T.index_deck hd ht, map_mul, pull_mul]

end ZilberPink.Energy.Hermitian.EndSheets
