import ZilberPink.CharacterRealization
import ZilberPink.CharacterInvariant

/-!
# Positive finite energy is invariant under the chart identifications
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Cut Hermitian

variable {B : Type*} [TopologicalSpace B] {q : ℕ} (D : Family B q)

variable {X Y : Plane} (e : Change X Y) (hf : ContDiff ℝ 1 (e.map : ℂ → ℂ))
    (hi : ContDiff ℝ 1 (e.map.symm : ℂ → ℂ)) (hd : e.Small) {r : ℕ}

include hf hi hd

theorem Change.positive_iff (ρ : X.G →* Mat r) :
    ((wholeValues X.cover ρ).Nonempty ∧ 0 < wholeEnergy X.cover ρ) ↔
      ((wholeValues Y.cover (ρ.comp e.loops.symm.toMonoidHom)).Nonempty ∧
        0 < wholeEnergy Y.cover (ρ.comp e.loops.symm.toMonoidHom)) := by
  rw [← e.wholeValues_moveCover,← e.wholeEnergy_moveCover]
  let m := moveMarking X.cover e.map hf hi
  have h := m.bounded_of_near (δ := 1/16) (by norm_num) (fun z _ => hd.2 z)
  have hk : (0:ℝ) < 1+9*(1/16) := by norm_num
  exact ⟨fun a => ⟨(m.compare hk h a.1).1,(m.log_compare hk h a.1 a.2).1⟩,
    fun b => ⟨(m.symm.compare hk (m.bounded_backward h) b.1).1,
      (m.symm.log_compare hk (m.bounded_backward h) b.1 b.2).1⟩⟩

theorem Change.eligible (χ : X.G → ℤ) : Positive X r χ ↔ Positive Y r (transfer e.loops χ) := by
  constructor
  · rintro ⟨ρ,hρ,hp⟩
    exact ⟨_,hρ.transport e.loops,(e.positive_iff hf hi hd ρ).mp hp⟩
  rintro ⟨σ,hσ,hp⟩
  let ρ := σ.comp e.loops.toMonoidHom
  have hρ := hσ.transport e.loops.symm
  change Realizes ((transfer e.loops).symm (transfer e.loops χ)) ρ at hρ
  rw [Equiv.symm_apply_apply] at hρ
  refine ⟨ρ,hρ,(e.positive_iff hf hi hd ρ).mpr ?_⟩
  have hh : ρ.comp e.loops.symm.toMonoidHom = σ :=
    MonoidHom.ext fun a => congrArg σ (e.loops.apply_symm_apply a)
  rwa [hh]

omit hf hi hd

theorem Family.positive_invariant (r : ℕ) :
    (D.sheets ℤ).Invariant (fun x => {χ | Positive (D.X x) r χ}) := by
  intro x y h χ
  let C := D.chart x
  exact (C.e y h).eligible (C.smooth y h) (C.inverse y h) (C.isSmall y h) χ

end
end ZilberPink.Energy.Characters
