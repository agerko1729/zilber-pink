import ZilberPink.CorrespondencePointGraph
import ZilberPink.CorrespondencePoint
import ZilberPink.LegendreAlgebraicity

/-!
# Field conjugation preserves the joint orbit dimension of elliptic pairs

It is the parameters that are conjugated. Neither the periods nor
the rational matching matrix are required to transform entrywise.
-/

namespace ZilberPink.Legendre

open Coordinates Filter
noncomputable section

variable {x y : ℂ}

theorem PeriodMatch.conjugate (h : PeriodMatch x y) (hx : x ∉ twice) (hy : y ∉ twice)
    (σ : ℂ ≃+* ℂ) : PeriodMatch (σ x) (σ y) := by
  obtain ⟨G,h₁,h₂,hr⟩ := PeriodSquare.graph_of_match hx hy h
  obtain ⟨H,h₃,h₄,ht,_,_⟩ := G.conjugate_rational hr σ
  simpa only [h₁,h₂,h₃,h₄] using H.match_center ht

theorem periodMatch_invariant (σ : ℂ ≃+* ℂ) (hx : x ∉ twice) (hy : y ∉ twice) :
    PeriodMatch (σ x) (σ y) ↔ PeriodMatch x y := by
  have hh (z : ℂ) (h : z ∉ twice) : σ z ∉ twice := by
    have h' : z ≠ 0 ∧ z ≠ 1 := by simpa [twice] using h
    have h'' : σ z ≠ 0 ∧ σ z ≠ 1 := ⟨(map_ne_zero σ).mpr h'.1,
      fun e => h'.2 (σ.injective (e.trans (map_one σ).symm))⟩
    simpa [twice] using h''
  refine ⟨fun h => ?_,fun h => h.conjugate hx hy σ⟩
  simpa only [RingEquiv.symm_apply_apply] using h.conjugate (hh _ hx) (hh _ hy) σ.symm

open Classical in
def pairRank (x y : ℂ) : ℤ :=
  if x ∈ exceptional ∧ y ∈ exceptional then 0
  else if x ∈ exceptional ∨ y ∈ exceptional ∨ PeriodMatch x y then 1 else 2

theorem pairRank_invariant (σ : ℂ ≃+* ℂ) (hx : x ∉ twice) (hy : y ∉ twice) :
    pairRank (σ x) (σ y) = pairRank x y := by
  classical
  have h₁ := exceptional_invariant σ x
  have h₂ := exceptional_invariant σ y
  have h₃ := periodMatch_invariant σ hx hy
  exact if_congr (and_congr h₁ h₂) rfl (if_congr (or_congr h₁ (or_congr h₂ h₃)) rfl rfl)

namespace Parameter

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (A B : Parameter M) (t : X)

theorem pairRank_eq :
    (A.variation.directSum B.variation rfl).pointOrbitRank t = pairRank (A.f t) (B.f t) := by
  let V := A.variation.directSum B.variation rfl
  have h₀ : V.pointOrbitRank t = 0 ↔ A.f t ∈ exceptional ∧ B.f t ∈ exceptional := by
    rw [A.variation.directSum_zero_iff B.variation rfl,A.rank_zero,B.rank_zero]
  have h₁ : V.pointOrbitRank t ≤ 1 ↔ A.f t ∈ exceptional ∨ B.f t ∈ exceptional ∨
      PeriodMatch (A.f t) (B.f t) := by
    have h := pointRank_le_one_iff (A.charts.covers t) (B.charts.covers t)
    rw [← A.charts.pointOrbitRank_zero_iff (A.charts.covers t),
      ← B.charts.pointOrbitRank_zero_iff (B.charts.covers t)] at h
    rw [← A.rank_zero t,← B.rank_zero t]
    exact h
  letI := M.t1
  have hu := A.variation.directSum_domain_le B.variation rfl (point t)
  have ha := A.variation.domain_le_one_low_rank (by decide) (point t)
  have hb := B.variation.domain_le_one_low_rank (by decide) (point t)
  simp only [Variation.domain_point] at hu ha hb
  have hn : 0 ≤ V.pointOrbitRank t := Filtered.rank_nonneg _ _
  change V.pointOrbitRank t ≤ _ at hu
  change V.pointOrbitRank t = pairRank _ _
  simp only [pairRank,← h₀,← h₁]
  split_ifs <;> omega

end Parameter

theorem PeriodSquare.pointRank_eq (z : PeriodSquare.Plane) :
    PeriodSquare.pair.pointOrbitRank z = pairRank (AffineLine.coord z.fst) (AffineLine.coord z.snd) :=
  PeriodSquare.A.pairRank_eq PeriodSquare.B z

end
end ZilberPink.Legendre
