import ZilberPink.DirichletHarmonicMinimum
import ZilberPink.DirichletHarmonicFamily
import ZilberPink.DirichletCriterionFamily

/-!
# Reciprocal sign from smooth harmonic Dirichlet solutions
-/

namespace ZilberPink.Energy

open Matrix Set Filter Hermitian MeasureTheory PathCover
open scoped Topology
noncomputable section

namespace Dirichlet

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {U : Set ℂ} {B : Deformation U}
    {K : FlatMetric X ρ} {S : Set ℂ} {t : ℂ}

def HarmonicSolutions.minimizing [Nonempty Ω] (M : HarmonicSolutions B K S t)
    (hc : IsCompact S) (hs : S ⊆ X.base) (hn : volume (frontier S) = 0) : SmoothSolutions B K S t where
  H := M.H
  equivariant := M.equivariant
  smooth := M.smooth
  minimum := by
    filter_upwards [M.moving] with s h
    obtain ⟨H,he,hb⟩ := h
    have ha := H.minimum _ (hc.image (B.e s).continuous) (image_mono hs)
      (image_null _ ((B.smooth s).differentiable (by simp)) hn) hb
    exact ⟨H.trial,hb,ha,fun p _ => congrFun he p⟩

namespace Deformation

def RoundHarmonic (B : Deformation U) (K : FlatMetric X ρ) (P : Finset ℂ) (R ε : ℝ) : Prop :=
  ∀ t ∈ U, ∀ n, Nonempty (HarmonicSolutions B K (round P R ε n) t)

theorem RoundHarmonic.roundSolutions [Nonempty Ω] {P : Finset ℂ} {R ε : ℝ} (h : B.RoundHarmonic K P R ε)
    (hp : X.base = (P : Set ℂ)ᶜ) (he : 0 < ε) : B.RoundSolutions K P R ε := by
  have hd : Exhausts (round P R ε) X.base := hp.symm ▸ round_exhausts P R he
  intro t ht n
  obtain ⟨M⟩ := h t ht n
  exact ⟨M.minimizing (hd.compact n) (hd.inside n) (core_null _ _ _)⟩

end Deformation
end Dirichlet

namespace Characters.Family

variable {B : Type} [TopologicalSpace B] [LocPathConnectedSpace B]
    {P : Finset ℂ} {q r : ℕ} (D : Family B q) {π : B → punctured P} (hc : IsCoveringMap π)
    (H : D.Branches π) (b : (D.sheets ℤ).Total) (hb : Positive (D.X b.proj) r b.label)

def HasRoundHarmonic (r : ℕ) : Prop :=
  ∀ u : (D.system b).Total, ∃ ρ : (D.X u.proj).G →* Mat r, Realizes u.label.val ρ ∧
    ∃ U : Set ℂ, IsOpen U ∧ (π u.proj).val ∈ U ∧
      ∃ M : Dirichlet.Deformation U, D.MovesBranches H b u M ∧
        ∃ K : FlatMetric (D.X u.proj).cover ρ, IntegrableOn K.baseDensity (D.X u.proj).cover.base ∧
          ∃ R ε : ℝ, 0 < ε ∧ M.RoundHarmonic K (D.X u.proj).P R ε

theorem roundSolutions_of_harmonic (h : D.HasRoundHarmonic H b r) : D.HasRoundSolutions H b r := by
  intro u
  obtain ⟨ρ,hρ,U,ho,hu,M,hM,K,hi,R,ε,hε,hs⟩ := h u
  let X := D.X u.proj
  letI : Nonempty (PathCover.Total X.w) := ⟨PathCover.point X.w⟩
  exact ⟨ρ,hρ,U,ho,hu,M,hM,K,hi,R,ε,hε,hs.roundSolutions rfl hε⟩

include hb in
theorem sign_of_round_harmonic (h : D.HasRoundHarmonic H b r) :
    ReciprocalSign (D.atlas b π hc) (D.energy b r) :=
  D.sign_of_round_solutions hc H b hb (D.roundSolutions_of_harmonic H b h)

end Characters.Family
end
end ZilberPink.Energy
