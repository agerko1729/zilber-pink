import ZilberPink.CharacterPositive
import ZilberPink.CharacterTraceRing

/-!
# Uniform bounds for the two energy terms under a small change of marking
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Cut Hermitian

variable {X Y : Plane} (e : Change X Y) (hf : ContDiff ℝ 1 (e.map : ℂ → ℂ))
    (hi : ContDiff ℝ 1 (e.map.symm : ℂ → ℂ)) (hd : e.Small) {r : ℕ} {χ : X.G → ℤ}

include hf hi hd in
theorem Change.value_compare (hχ : Positive X r χ) :
    value X r χ ≤ 2*value Y r (transfer e.loops χ) ∧
      value Y r (transfer e.loops χ) ≤ 2*value X r χ := by
  have hy := (e.eligible hf hi hd χ).mp hχ
  let ρ := hχ.choose
  have hρ : Realizes χ ρ := hχ.choose_spec.1
  let m := moveMarking X.cover e.map hf hi
  have h := m.bounded_of_near (δ := 1/16) (by norm_num) (fun z _ => hd.2 z)
  obtain ⟨_,h₁,h₂⟩ := m.compare (show (0:ℝ) < 1+9*(1/16) by norm_num) h (hχ.nonempty hρ)
  rw [e.wholeEnergy_moveCover,← hχ.energy_eq hρ,← hy.energy_eq (hρ.transport e.loops)] at h₁ h₂
  constructor <;> linarith only [h₁,h₂,hχ.pos,hy.pos]

def NearTrace (X : Plane) (χ : X.G → ℤ) (Y : Plane) (ψ : Y.G → ℤ) : Prop :=
  ∃ e : Change X Y, ContDiff ℝ 1 (e.map : ℂ → ℂ) ∧ ContDiff ℝ 1 (e.map.symm : ℂ → ℂ) ∧
    e.Small ∧ ψ = transfer e.loops χ
theorem uniform_near (h : Positive X r χ) (a : TraceOver X r χ) :
    ∃ k : ℕ, ∀ (Y : Plane) (ψ : Y.G → ℤ), NearTrace X χ Y ψ → Positive Y r ψ ∧ TraceOver Y r ψ ∧
      value Y r ψ ≤ k ∧ (value Y r ψ)⁻¹ ≤ k := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max (2*value X r χ) (2/value X r χ))
  refine ⟨k,?_⟩
  rintro Y ψ ⟨e,hf,hi,hd,rfl⟩
  have hb := (e.eligible hf hi hd χ).mp h
  obtain ⟨hu,hl⟩ := e.value_compare hf hi hd h
  refine ⟨hb,(TraceOver.transfer_iff e.loops χ).mp a,hl.trans ((le_max_left ..).trans hk.le),?_⟩
  refine le_trans ?_ ((le_max_right ..).trans hk.le)
  rw [← one_div,div_le_div_iff₀ hb.pos h.pos,one_mul]
  exact hu

theorem Family.near_trace {B : Type} [TopologicalSpace B] {q : ℕ} (D : Family B q)
    (b : (D.sheets ℤ).Total) : ∀ᶠ a in 𝓝 b, NearTrace (D.X b.proj) b.label (D.X a.proj) a.label := by
  filter_upwards [(D.sheets ℤ).eventually_point b] with a ha
  obtain ⟨k,hk⟩ := ha
  let C := D.chart b.proj
  exact ⟨C.e _ k,C.smooth _ k,C.inverse _ k,C.isSmall _ k,eq_of_heq (Sheets.Total.mk.inj hk).2⟩

end
end ZilberPink.Energy.Characters
