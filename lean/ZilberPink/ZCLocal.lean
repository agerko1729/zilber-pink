import ZilberPink.YXCompact
import ZilberPink.YXWeight

/-!
# Local equivariant metrics and smooth cutoffs
-/

namespace ZilberPink.Energy.Hermitian

open Filter Set Matrix
open scoped Topology Matrix.Norms.Elementwise ComplexOrder

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    (X : FlatCover F Ω) (ρ : F →* Mat r) (U W : Set ℂ)

structure LocalMetric where
  H : Ω → ℂ → Mat r
  pos : ∀ p, X.z p ∈ U → (H p (X.z p)).PosDef
  smooth : ∀ p, X.z p ∈ U → ContDiffAt ℝ 1 (H p) (X.z p)
  agrees : ∀ p, X.z p ∈ U → ∀ᶠ q in 𝓝 p, H q (X.z q) = H p (X.z q)
  deck : ∀ a p, X.z p ∈ U → H (X.deck a p) (X.z p) = pull (ρ a) (H p (X.z p))

/-- Equal to one near each base point outside W, zero near
each base point outside U. -/
structure EndCut where
  f : ℂ → ℝ
  smooth : ∀ z ∈ X.base, ContDiffAt ℝ 1 f z
  bound : ∀ z ∈ X.base, f z ∈ Icc 0 1
  zero : ∀ z ∈ X.base, z ∉ U → ∀ᶠ w in 𝓝 z, f w = 0
  one : ∀ z ∈ X.base, z ∉ W → ∀ᶠ w in 𝓝 z, f w = 1

variable {X U W}

omit [Group F] in
theorem exists_endCut (hu : IsOpen U) (hw : IsOpen W) (he : X.base ⊆ U ∪ W) :
    Nonempty (EndCut X U W) := by
  obtain ⟨a, b, h⟩ := Cut.weights hu hw he
  have hp (z : ℂ) (hz : z ∈ X.base) : 0 < a.f z + b.f z :=
    (h z hz).elim (fun t => add_pos_of_pos_of_nonneg t (b.nn z)) (fun t => add_pos_of_nonneg_of_pos (a.nn z) t)
  refine ⟨⟨fun z => a.f z / (a.f z + b.f z), ?_, ?_, ?_, ?_⟩⟩
  · exact fun z hz => a.smooth.contDiffAt.div (a.smooth.add b.smooth).contDiffAt (hp z hz).ne'
  · exact fun z hz => ⟨div_nonneg (a.nn z) (hp z hz).le,
      (div_le_one (hp z hz)).mpr (le_add_of_nonneg_right (b.nn z))⟩
  · intro z hz ht
    filter_upwards [a.off z hz ht] with w he'
    rw [he', zero_div]
  intro z hz ht
  filter_upwards [b.off z hz ht, X.open_base.mem_nhds hz] with w he' hh
  have hpos := hp w hh
  rw [he', add_zero] at hpos ⊢
  exact div_self hpos.ne'

end ZilberPink.Energy.Hermitian
