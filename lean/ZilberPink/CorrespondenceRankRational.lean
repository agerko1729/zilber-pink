import ZilberPink.CorrespondenceRankSign
import ZilberPink.CorrespondenceRankSchur

/-!
# A nonconstant complex projective match has a rational representative
-/

namespace ZilberPink.Legendre

open Coordinates
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {x : X} {A B : UpperCharts M} {T : Mat 2}

theorem MatchGerm.rational (h : MatchGerm A B T x x) (hs : M.Smooth)
    (hn : ¬ M.Near x (fun y => A.value x y = A.value x x)) (ht : T.det ≠ 0) :
    ∃ e : RationalChange 2, ∃ c : ℂ, c ≠ 0 ∧ T = c • e.l := by
  classical
  obtain ⟨L⟩ := hs.2.exists_local_plot x
  let ρ := A.variation.piMatrices (M.point x)
  let τ := B.variation.piMatrices (M.point x)
  have hi : Scott.Irreducible ρ := A.variation.irreducible_two_of_period hs x (period_pos_of_nonconstant A L hn)
  have hr (U : UpperCharts M) (σ : ℂ ≃+* ℂ) (g : FundamentalGroup M.Points (M.point x)) :
      (U.variation.piMatrices (M.point x) g).map σ = U.variation.piMatrices (M.point x) g := by
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g at hγ
    subst g
    exact (U.variation.transportChange γ).map_l_aut σ
  let μ := fun g => if T * ρ g = τ g * T then τ g else -(τ g)
  apply rational_of_irreducible_intertwiner hi μ (hr A) _ ht
  · intro g
    unfold μ
    split_ifs with hg
    · exact hg
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g at hγ
    subst g
    exact (h.signed_loop hs hn ht γ).resolve_left hg
  intro σ g
  have he : (τ g).map σ = τ g := hr B σ g
  unfold μ
  split_ifs
  · exact he
  rw [Matrix.map_neg _ σ.map_neg,he]

theorem rational_match {A B : Parameter M} (hs : M.Smooth)
    (hn : ¬ M.Near x (fun y => A.charts.value x y = A.charts.value x x)) (hT : T.det ≠ 0)
    (he : M.Near x (fun y => Matches T (A.charts.value x y) (B.charts.value x y))) :
    ∃ e : RationalChange 2, ∃ c : ℂ, c ≠ 0 ∧ T = c • e.l :=
  MatchGerm.rational he hs hn hT

end
end ZilberPink.Legendre
