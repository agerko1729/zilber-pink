import ZilberPink.HodgePatchesProject
import ZilberPink.LowFamilyRelations

/-!
# Lifting relations on equation coefficients through a free initial frame
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}

open FrameTuple FreeCoordinates
variable {h n q : ℕ} {p : Vec (h+r*r)} {C : Specialization.Chart p n}
    {w : Vec h → Space d l} {v : Vec h → Fin l → ℂ} {x : punctured P}

namespace Filtered

open ArithmeticKernel
local notation "k₀" => algebraicClosure ℚ ℂ
variable {a : Fin r → ℤ} {u : ℤ} {e : ℕ}

open BoundaryFamily RealizedFamily
variable {W : Slots d l → Ring h} {Q B : FamilyMatrix h r} {N : Mat r}
    {V : Variation (AffineLine.model P) r} {S : Set (Path x x)} {t : Vec n}

theorem saturated_specializes_of_base (H : Saturated (markingSlots h r) p)
    {z : Vec (h+r*r)} (hs : Specialization.Specializes (base h r p) (base h r z)) :
    Specialization.Specializes p z := by
  cases h with
  | zero => exact same_base_specializes H (fun _ ht => ht) (Subsingleton.elim _ _)
  | succ h =>
    let s : Fin ((h+1)+r*r) → Fin (h+1) := Fin.append id (fun _ => 0)
    have he (b : Vec (h+1)) : base (h+1) r (b ∘ s) = b := by
      funext i
      simp only [base,s,Function.comp_apply,Fin.append_left,id_eq]
    have ht := specializes_proj s hs
    have hk := same_base_specializes H (y := p) (fun _ u => u) (he (base (h+1) r p))
    exact same_base_specializes H (fun q hq => ht q (hk q hq)) (he (base (h+1) r z)).symm

theorem specializes_fixed_entry {y z : Vec h} (hs : Specialization.Specializes y z) (i : Fin h)
    (hi : IsAlgebraic ℚ (y i)) : z i = y i := by
  let b : k₀ := ⟨_,mem_algebraicClosure_iff.mpr hi⟩
  have he := hs (MvPolynomial.X i - MvPolynomial.C b)
  simp only [MvPolynomial.eval₂_sub,MvPolynomial.eval₂_X,MvPolynomial.eval₂_C,sub_eq_zero] at he
  exact he rfl

/-- Only relations on the unmarked tuple are imposed on nearby frames. -/
theorem lift_unmarked (H : Saturated (markingSlots h r) p) (hN : N.det ≠ 0)
    (ht : Good C t) :
    ∃ L : Vec (h+r*r) → Vec n, Tendsto L (𝓝 (unmark N (C.g t))) (𝓝 t) ∧
      ∀ᶠ y in 𝓝 (unmark N (C.g t)), Specialization.Specializes (source C t) (base h r y) →
        C.g (L y) = changeMark N y ∧ source C (L y) = base h r y := by
  let L := retract C ∘ changeMark N
  have hu := (changeMark_analytic N (unmark N (C.g t))).continuousAt.tendsto
  rw [remark_unmark _ hN] at hu
  have hv := (retract_continuous C).tendsto (C.g t)
  rw [ht.2.1] at hv
  refine ⟨L,hv.comp hu,?_⟩
  filter_upwards [hu.eventually ht.2.2.2] with y hy hs
  have he := specializes_base ht.2.2.1.self_of_nhds
  have hz : Specialization.Specializes p (changeMark N y) := by
    apply saturated_specializes_of_base H
    rw [preserves_base]
    exact fun q hq => hs q (he q hq)
  exact ⟨hy hz,(congrArg (base h r) (hy hz)).trans (preserves_base _ _)⟩


end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
