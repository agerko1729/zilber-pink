import ZilberPink.ABKLoops
import ZilberPink.ABKMonodromy
import ZilberPink.ZKPlane

/-!
# Affine lines with at most one point removed

Translation identifies a once-punctured plane with the multiplicative
group of the complex numbers. Its loop classes commute, and every
polarized integral variation on the corresponding model has period
rank zero. The puncture may be transcendental.
-/

namespace ZilberPink.Coordinates.AffineLine

open Set ZilberPink.PathCover

variable (p : ℂ)

private noncomputable def base : punctured {p} := ⟨p + 1, by simp [punctured]⟩

private noncomputable def multiply (v : punctured {p} × punctured {p}) : punctured {p} :=
  ⟨p + (v.1.val - p) * (v.2.val - p), by
    have ha : v.1.val ≠ p := by simpa only [punctured, mem_compl_iff, Finset.mem_coe,
      Finset.mem_singleton] using v.1.property
    have hb : v.2.val ≠ p := by simpa only [punctured, mem_compl_iff, Finset.mem_coe,
      Finset.mem_singleton] using v.2.property
    simp [punctured, sub_ne_zero.mpr ha, sub_ne_zero.mpr hb]⟩

private theorem loops_solvable :
    IsSolvable (FundamentalGroup (model {p}).Points (classicalLine {p} (base p))) := by
  apply PathCover.solvable_loops_of_mul_homeomorph (classicalLine {p}) (multiply p)
  · unfold multiply
    fun_prop
  · intro a
    apply Subtype.ext
    change p + (p + 1 - p) * (a.val - p) = a.val
    ring
  · intro a
    apply Subtype.ext
    change p + (a.val - p) * (p + 1 - p) = a.val
    ring

theorem constantPeriods_singleton : (model {p}).ConstantPeriods := by
  let z := (model {p}).value (classicalLine {p} (base p))
  haveI : IsSolvable (FundamentalGroup (model {p}).Points ((model {p}).point z)) := loops_solvable p
  intro r V
  exact (model {p}).constantPeriods_of_solvable_loops (smooth {p}) z ⊤ V

theorem constantPeriods_empty : (model ∅).ConstantPeriods := fun V => period_zero_empty V

theorem constantPeriods_of_card_le_one {P : Finset ℂ} (h : P.card ≤ 1) : (model P).ConstantPeriods := by
  rcases Nat.eq_zero_or_pos P.card with he | he
  · rw [Finset.card_eq_zero.mp he]
    exact fun V => constantPeriods_empty V
  obtain ⟨q,rfl⟩ := Finset.card_eq_one.mp (by omega : P.card = 1)
  exact fun V => constantPeriods_singleton q V

end ZilberPink.Coordinates.AffineLine
