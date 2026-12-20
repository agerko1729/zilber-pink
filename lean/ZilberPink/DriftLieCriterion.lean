import ZilberPink.DriftLieRank
import ZilberPink.SpinFieldThree
import ZilberPink.SpinArithFrame

/-!
# Testing an arithmetic filtered equation at one parameter

A single field derivation moving the parameter and normalizing
the point Lie algebra via the frame discrepancy suffices.
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Filter Set Function Infinitesimal
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r n : ℕ} {δ : ArithmeticDerivation} {F : ℂ → Mat r} {x : ℂ}

open AffineLine PlaneVariation Permuted
variable {P : Finset ℂ} {W : Variation (model P) r} {i : Space P}

theorem Sample.not_special_of_normalizes (h : Sample δ F (fun _ => 0) (coord i))
    (ha : ∀ᶠ t in 𝓝 (coord i), AtSite W i F t) (hd : δ (coord i) ≠ 0)
    (hz : discrepancy δ F (fun _ => 0) (coord i) ∈ lie (normalizer (W.pointLieSpace i))) :
    point i ∉ W.data.special := by
  have hn : point i ≠ whole (Space P) := by
    intro he
    have h₀ : sdim (point i) = 0 := (ClosedFamily.plane P).point_dim i
    rw [he,sdim_whole P] at h₀
    omega
  intro he
  have hl := W.domain_lt_of_special_smooth (smooth P) he (lt_of_le_of_ne (le_whole _) hn)
  rw [W.domain_point,h.rank_of_normalizes ha hd hz] at hl
  exact hl.false

theorem Sample.not_special_of_mem_lie (h : Sample δ F (fun _ => 0) (coord i))
    (ha : ∀ᶠ t in 𝓝 (coord i), AtSite W i F t) (hd : δ (coord i) ≠ 0)
    (hz : discrepancy δ F (fun _ => 0) (coord i) ∈ W.pointLieSpace i) :
    point i ∉ W.data.special :=
  h.not_special_of_normalizes ha hd (lie_normalizer_iff.mpr (GradingLie.closed_lie _ _ hz))

namespace LieTest

variable {A : ℂ → Mat r} (C : Realization W A)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (hr : Regular P A) (ha : ArithmeticRegular P A)
    (hf : FlatForm.Adapted C (fun _ => 1))

include hf in
theorem site (i : Space P) : ∀ᶠ t in 𝓝 (coord i), AtSite W i (C.C i) t := by
  filter_upwards [(PathCover.isOpen_punctured P).eventually_mem (coord_notMem i),hf.flat_steps i] with t ht hm
  exact ⟨ht,hm.1,by simpa only [FlatForm.flat,mul_one] using hm.2⟩

include hp hr ha in
theorem sample (i : Space P) (δ : ArithmeticDerivation) : Sample δ (C.C i) (fun _ => 0) (coord i) := by
  have he := C.equation_near i
  refine Sample.of_system hr (coord_notMem i) ?_ (he.mono fun _ h => h.2) he.self_of_nhds.1
  filter_upwards [(PathCover.isOpen_punctured P).eventually_mem (coord_notMem i)] with u hu
  simpa only [SolvesAt,PointField.arithmetic_velocity δ ha hr hp hu,mul_zero,zero_mul,sub_zero,zero_add] using
    hasDerivAt_const u (0:Mat r)

include hp hr ha hf

theorem not_special (hd : δ (coord i) ≠ 0)
    (hz : discrepancy δ (C.C i) (fun _ => 0) (coord i) ∈ lie (normalizer (W.pointLieSpace i))) :
    point i ∉ W.data.special :=
  (sample C hp hr ha i δ).not_special_of_normalizes (site C hf i) hd hz

theorem arithmetic_specials
    (h : ∀ i : Space P, ¬ IsAlgebraic ℚ (coord i) → ∃ δ : ArithmeticDerivation, δ (coord i) ≠ 0 ∧
      discrepancy δ (C.C i) (fun _ => 0) (coord i) ∈ lie (normalizer (W.pointLieSpace i))) :
    W.ArithmeticSpecials (B:=ClosedFamily.plane P) := by
  intro Y hY
  by_cases he : Y = whole (Space P)
  · rw [he]
    exact (model P).definedOverAlgebraics_univ
  obtain ⟨i,rfl⟩ := eq_point_of_lt_curve ((model P).height_lt_top _) (sdim_whole P).le he
  apply (singleton_defined_iff (stable_of_algebraic hp) i).mpr
  by_contra hn
  obtain ⟨δ,hd,hz⟩ := h i hn
  exact not_special C hp hr ha hf hd hz hY

end LieTest

end
end ZilberPink.Fuchsian.SpinSquare
