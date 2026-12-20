import ZilberPink.HodgePatchesBase
import ZilberPink.AdherenceDatum
import ZilberPink.ProjectiveDensity

/-!
# Lifting conjugate parameters to the local sheet of a geometric family
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

namespace Equations
namespace Filtered
namespace Exceptional
variable {l q : ℕ}
open ComplexGerms Energy.Characters Separation ProjectionPatches
variable {T : ModelObj} {D : Family T.M.Points q} {b : (D.sheets ℤ).Total}
    {j : Fin T.n} {A : Set (Vec T.n)} {w : Vec T.n} {s : Fin l → Fin T.n} {O : Set (Vec T.n)}

theorem separated_on_subset {A B : Set (Vec q)} {z : Vec q}
    (hs : SeparatedOn B z) (ha : z ∈ A) (h : A ⊆ B) : SeparatedOn A z := by
  obtain ⟨_,k,hk⟩ := hs
  refine ⟨ha,k,hk.mono ?_⟩
  rintro d hd p hp ⟨x,hx,hn⟩
  exact hd p hp ⟨x,h hx,hn⟩

theorem lift_separated (ht : T.M.StableOverAlgebraics)
    (hj : T.M.rep (T.M.value b.proj) j ≠ 0) (hw : T.M.chart j (T.M.value b.proj) = w)
    (hg : T.M.arithmeticClosure {T.M.value b.proj} = univ)
    (h : ∃ᶠ y in 𝓝 w, y ∈ A ∧ SeparatedOn (parameterClosure w) y ∧ ∃ σ : ArithmeticAut, σ ∘ w = y) :
    ∃ᶠ c in 𝓝 b, T.M.rep (T.M.value c.proj) j ≠ 0 ∧
      T.M.chart j (T.M.value c.proj) ∈ A ∧
      SeparatedOn (affineParameters T j) (T.M.chart j (T.M.value c.proj)) := by
  have hh := generic_chart T j hj hg
  rw [hw] at hh
  have hs : affineParameters T j ⊆ parameterClosure w := fun _ hy p hp he => hh.2 p hp he _ hy
  intro hn
  have hp := (D.sheets ℤ).covering.isOpenMap.image_mem_nhds hn
  obtain ⟨W,hW,he⟩ := ((T.M.eventually_point_iff _ _).mp hp).in_chart hj
  change W ∈ 𝓝 (T.M.chart j (T.M.value b.proj)) at hW
  rw [hw] at hW
  obtain ⟨y,⟨ha,hy,σ,hσ⟩,hwy⟩ := (h.and_eventually hW).exists
  obtain ⟨hj',hy'⟩ := ht.chart_act σ hj
  rw [hw,hσ] at hy'
  obtain ⟨c,hc,hcy⟩ := he _ hj' (hy'.symm ▸ hwy)
  apply hc
  have he' : T.M.value c.proj = ht.act σ (T.M.value b.proj) := congrArg T.M.value hcy
  rw [he',hy']
  exact ⟨hj',ha,separated_on_subset hy ⟨_,hj',hy'⟩ hs⟩

/-- Finite orbit in the whole base, tested only on nearby
separated parameters in the named locus. -/
def separatedOrbits (b : (D.sheets ℤ).Total) (j : Fin T.n) (A : Set (Vec T.n)) :=
  ∀ᶠ c in 𝓝 b, T.M.rep (T.M.value c.proj) j ≠ 0 →
    T.M.chart j (T.M.value c.proj) ∈ A → SeparatedOn (affineParameters T j) (T.M.chart j (T.M.value c.proj)) →
    ((D.sheets ℤ).reached c c.proj).Finite

theorem finiteIndex_of_separated [LocPathConnectedSpace T.M.Points] (ht : T.M.StableOverAlgebraics)
    (hj : T.M.rep (T.M.value b.proj) j ≠ 0) (hw : T.M.chart j (T.M.value b.proj) = w)
    (hg : T.M.arithmeticClosure {T.M.value b.proj} = univ)
    (h : ∃ᶠ y in 𝓝 w, y ∈ A ∧ SeparatedOn (parameterClosure w) y ∧ ∃ σ : ArithmeticAut, σ ∘ w = y)
    (he : separatedOrbits b j A) : (D.stabilizer b).FiniteIndex := by
  letI := Equation.path_local (D.sheets ℤ).covering.isLocalHomeomorph
  have hh : ∀ᶠ a in 𝓝 b, Joined b a := (IsOpen.pathComponent b).mem_nhds (Joined.refl _)
  obtain ⟨c,⟨hc,hs,ht⟩,he,hj⟩ := ((lift_separated ht hj hw hg h).and_eventually (he.and hh)).exists
  rw [Subgroup.finiteIndex_iff,D.index_joined hj,D.index_eq_card]
  exact ((ncard_pos (he hc hs ht)).mpr ⟨c.label,Joined.refl _⟩).ne'

end Exceptional

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
