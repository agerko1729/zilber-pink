import ZilberPink.BKUReturnPointFilling
import ZilberPink.BKUReturnPointBasis
import ZilberPink.IrredFactorsShort

/-!
# Exact point excess one on independent lists

The list length is the orbit dimension even on the arithmetic
input. Only points at the first strict threshold are tested.
-/

namespace ZilberPink.Coordinates.RankOneProducts

open Set WeightedVariation Function
noncomputable section
variable {B : ModelObj}

def ExactPoints (L : List (WeightedVariation B.M 0)) (Y : Subvariety B.X) : Set B.X :=
  {x ∈ (Y : Set B.X) | B.M.AlgebraicPoint x ∧ (sum L).V.pointOrbitRank x + sdim Y + 1 = (L.length : ℤ)}

def ShortPointTest : Prop :=
  ∀ (B : ModelObj) (_ : B.M.StableOverAlgebraics) (L : List (WeightedVariation B.M 0)),
    (∀ U ∈ L, FillsOne U) → Fills (sum L) → ∀ Y : Subvariety B.X,
      Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X) →
      0 < sdim Y → sdim Y < (L.length : ℤ) → (L.length : ℤ) ≤ 2 * (sdim Y + 1) →
      (sum L).V.data.a Y = (L.length : ℤ) → ¬(Y : Set B.X) ⊆ closure (ExactPoints L Y)

theorem FillingPointTest.short (h : FillingPointTest) : ShortPointTest := by
  intro B hb L hL hp Y hY _ _ _ hr
  obtain ⟨D,hD,hn,hd⟩ := h B hb L hL hp Y hY
  refine fun he => hn (he.trans (closure_minimal ?_ hD))
  rintro x ⟨hx,ha,he⟩
  exact hd x hx ((hb.singleton_iff_algebraicPoint x).mpr ha) (by rw [Variation.source_defect_sdim,hr]; omega)

variable {hb : B.M.StableOverAlgebraics} {Y : Subvariety B.X}
    (h : ShortPointTest) (L : List (WeightedVariation B.M 0))
    (hL : ∀ U ∈ L, Origin hb U) (hY : Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X))
    (hs : (L.length : ℤ) ≤ 2 * (sdim Y + 1))
    (hr : (sum L).V.data.a Y = (L.length : ℤ))

include h hL hY hs hr in
theorem ShortPointTest.exact_origin : ¬ (Y : Set B.X) ⊆ closure (ExactPoints L Y) := by
  intro hd
  obtain ⟨x,hx⟩ := Y.isIrreducible.1
  obtain ⟨z,hz,_,heq⟩ := (mem_closure_iff_frequently.mp (hd hx)).exists
  have h₀ : 0 ≤ (sum L).V.pointOrbitRank z := Filtered.rank_nonneg _ _
  have hl : point z ≤ Y := singleton_subset_iff.mpr hz
  have h₁ : 0 < sdim Y := by
    rcases hl.eq_or_lt with he | ht
    · rw [←he,Variation.domain_point] at hr
      rw [←he,B.point_dim] at heq
      omega
    have hh := sdim_strictMono B.smooth.1 ht
    rwa [B.point_dim] at hh
  obtain ⟨A,ha,K,hK,hp,hk,f,hf,hi,he,hu⟩ := exists_filling_graph hb L hL
  let Z := hf.imageClosure Y
  have hy : sdim Z = sdim Y := hf.sdim_imageClosure_eq_of_injOn Y hi.injOn
  have hZ : (sum K).V.data.a Z = (K.length : ℤ) := by
    rw [hk,←hr,hu]
    exact ((sum K).V.pullback_ranks hf A.smooth Y).2.symm
  apply h A ha K hK hp Z (hf.imageClosure_defined hb ha he hY) (by omega) (by omega) (by omega) hZ
  apply closure_minimal (image_subset_iff.mpr (hd.trans ?_)) isClosed_closure
  apply closure_minimal _ (isClosed_closure.preimage hf.continuous)
  rintro t ⟨ht,ha',hr'⟩
  refine subset_closure ⟨subset_closure ⟨t,ht,rfl⟩,?_,?_⟩
  · apply (ha.singleton_iff_algebraicPoint _).mp
    apply (ha.definedOverAlgebraics_iff_invariant isClosed_singleton).mpr
    intro σ
    rw [image_singleton,←he,hb.act_of_algebraicPoint σ ha']
  rw [hy,hk]
  rw [hu] at hr'
  exact hr'

end
end ZilberPink.Coordinates.RankOneProducts
