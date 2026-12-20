import ZilberPink.StrataTubeUniform

/-!
# Keeping only selected punctures without changing the parameter space
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Energy.Characters AffineLine TubeModel

open Fuchsian.Infinitesimal.Equations Fuchsian.Infinitesimal.Equations.Filtered.Exceptional
open LowerDimension
namespace TubeModel

variable {k n l q d : ℕ} {P : Finset ℂ} {w : ℂ} (D : Envelope P w)

theorem Envelope.deletion {Q : Finset ℂ} (h : Q ⊆ P) :
    ∃ U : Envelope Q w, (U.b ∈ Family.exceptionalParameters U.T U.j ↔
      D.b ∈ Family.exceptionalParameters D.T D.j) := by
  have ha (i : Fin Q.card) : ∃ j : Fin P.card,
      (D.v j).value D.b = numbered Q i := by
    have hz : numbered Q i ∈ (D.F.X D.b).P := by
      rw [D.center]
      exact h (numbering Q i).property
    change numbered Q i ∈ range (fun j => (D.v j).value D.b)
    rw [D.presents]
    exact hz
  choose e he using ha
  have hi : Injective e := by
    intro i j h
    apply numbered_injective
    rw [← he,← he,h]
  let s := D.s ∘ e
  have ht (t : D.T.X) : t ∈ admissible (j := D.j) s w := by
    have hz : D.T.M.chart D.j t ∘ s = (fun i => (D.v i).value (D.T.M.point t)) ∘ e :=
      funext fun i => (D.site _ _).symm
    constructor
    · rw [hz]
      exact (D.injective _).comp hi
    intro i hv
    let t' := D.T.M.point t
    have hx := (D.F.X t').w.property
    apply hx
    rw [D.mark,← D.presents]
    exact ⟨e i,(D.site _ _).trans hv⟩
  have hu : D.T.M.chart D.j (D.T.M.value D.b) ∘ s = numbered Q :=
    funext fun i => (D.site _ _).symm.trans (he i)
  exact ⟨makeEnvelope D.ht D.hj Q s w ht _ D.generic hu,Iff.rfl⟩

theorem AlwaysExceptional.mono {Q : Finset ℂ} (h : AlwaysExceptional Q) (hi : Q ⊆ P) :
    AlwaysExceptional P := by
  intro w hw D
  obtain ⟨U,hU⟩ := D.deletion hi
  exact hU.mp (h w hw U)

end TubeModel
end
end ZilberPink.Coordinates
