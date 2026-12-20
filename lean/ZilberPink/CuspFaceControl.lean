import ZilberPink.CuspFaceEscape
import ZilberPink.CuspFaceLeading

/-!
# Control of singular moduli without an oblique branch prescription
-/

namespace ZilberPink.Legendre.CuspFace

open Filter Set Polynomial AtInfinity
open scoped Topology
noncomputable section

open CM CuspBalance CuspBranches

def RegularInfinity (P : Bivar) : Prop :=
  P ≠ 0 ∧ ∀ σ : ℂ ≃+* ℂ, Distant (fun z => ‖(AtInfinity.twist σ P).leadingCoeff.eval z‖)

theorem regularInfinity_of_axis {P : Bivar} (h : Axis P.leadingCoeff) : RegularInfinity P := by
  refine ⟨leadingCoeff_ne_zero.mp h.1,fun σ => ?_⟩
  rw [leading_twist]
  exact distant_axis (h.map σ)

theorem principal_control {P : Bivar} (hp : P ≠ 0) (h : Distant (fun z => ‖P.leadingCoeff.eval z‖)) :
    ∃ B : ℕ, ∀ n x y, Dominant n x y → jInvariant x = modulus n →
      value P (jInvariant x) (jInvariant y) = 0 → Controlled B x y := by
  obtain ⟨R,A,B,_,ha⟩ := alternative hp
  obtain ⟨D,hD⟩ := h A
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ha.and hD)
  refine ⟨max (max N D) B,fun n x y hxy hx hh => ?_⟩
  by_cases hy : discIndex y ≤ max (max N D) B
  · exact .inr (.inl hy)
  have hk := hxy.2.2.2.1
  obtain ⟨ha,hd⟩ := hN n (by omega)
  rcases ha x y hxy hx hh with hl | hl
  · exact ((hd y hxy.2.1 (by omega) hk).not_ge hl.2).elim
  exact .inr (.inr (hl.mono (le_max_right ..)))

theorem RegularInfinity.control {P : Bivar} (h : RegularInfinity P) :
    ∃ B : ℕ, ∀ x ∈ exceptional, ∀ y ∈ exceptional, value P (jInvariant x) (jInvariant y) = 0 →
      discIndex y ≤ discIndex x → Controlled B x y := by
  have ht (σ : ℂ ≃+* ℂ) : AtInfinity.twist σ P ≠ 0 := by
    apply leadingCoeff_ne_zero.mp
    rw [leading_twist]
    exact Polynomial.map_ne_zero (leadingCoeff_ne_zero.mpr h.1)
  obtain ⟨U,hU,hu⟩ := finite_twists P
  choose b hb using fun σ => principal_control (ht σ) (h.2 σ)
  obtain ⟨B,hB⟩ := (hU.image b).bddAbove
  refine ⟨B,fun x hx y hy hh hl => ?_⟩
  obtain ⟨σ,hσ⟩ := conjugate_dominant hx
  obtain ⟨τ,hτ,H⟩ := hu σ
  have hp : Dominant (discIndex x) (σ x) (σ y) :=
    ⟨exceptional_stable hx σ,exceptional_stable hy σ,(discIndex_stable hx σ).le,
      (discIndex_stable hy σ).le.trans hl,.inl hσ⟩
  exact (hb τ _ _ _ hp hσ (H x hx y hy hh)).of_map hx hy (hB ⟨τ,hτ,rfl⟩)

theorem controlled {P Q : Bivar} (hp : RegularInfinity P) (hq : RegularInfinity Q) :
    ∃ B : ℕ, ∀ x ∈ exceptional, ∀ y ∈ exceptional, value P (jInvariant x) (jInvariant y) = 0 →
      value Q (jInvariant y) (jInvariant x) = 0 → Controlled B x y := by
  obtain ⟨A,hA⟩ := hp.control
  obtain ⟨B,hB⟩ := hq.control
  refine ⟨max A B,fun x hx y hy he hf => ?_⟩
  rcases le_total (discIndex y) (discIndex x) with h | h
  · rcases hA x hx y hy he h with h | h | h
    · exact .inl (h.trans (le_max_left ..))
    · exact .inr (.inl (h.trans (le_max_left ..)))
    exact .inr (.inr (h.mono (le_max_left ..)))
  rcases hB y hy x hx hf h with h | h | h
  · exact .inr (.inl (h.trans (le_max_right ..)))
  · exact .inl (h.trans (le_max_right ..))
  exact .inr (.inr (h.symm.mono (le_max_right ..)))

end
end ZilberPink.Legendre.CuspFace
