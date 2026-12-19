import ZilberPink.CharacterFamily
import ZilberPink.YPTrace

/-!
# An ordinary point chosen continuously from the unmarked configuration
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover
namespace FreeMark

def radius (S : Finset ℂ) : ℝ := 1 + ∑ z ∈ S, ‖z‖

theorem radius_one (S : Finset ℂ) : 1 ≤ radius S :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem gap (S : Finset ℂ) {z : ℂ} (hz : z ∈ S) :
    1 ≤ dist (radius S : ℂ) z := by
  have hh := norm_sub_norm_le (radius S : ℂ) z
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (radius_one S)),← dist_eq_norm] at hh
  have h := Finset.single_le_sum (s := S) (fun x _ => norm_nonneg x) hz
  exact le_trans (by unfold radius; linarith only [h]) hh

def plane (S : Finset ℂ) : Plane :=
  ⟨S,⟨(radius S : ℂ),by
    intro h
    have ht := gap S h
    rw [dist_self] at ht
    exact not_le_of_gt zero_lt_one ht⟩⟩

theorem radius_eq {q : ℕ} {S : Finset ℂ} {p : Fin q → ℂ} (hi : Injective p) (hr : range p = S) :
    radius S = 1 + ∑ i, ‖p i‖ := by
  classical
  have he : S = Finset.univ.image p := by
    apply Finset.coe_injective
    simpa only [Finset.coe_image,Finset.coe_univ,image_univ] using hr.symm
  rw [radius,he,Finset.sum_image hi.injOn]

theorem scale {S : Finset ℂ} (hn : S.Nonempty) {L A : ℝ} (hL : 0 ≤ L)
    (hA : L+S.card ≤ A) (hs : ∀ z ∈ S, ‖z‖ ≤ Real.exp L)
    (hg : ∀ z ∈ S, ∀ y ∈ S, z ≠ y → Real.exp (-L) ≤ dist z y) :
    Cut.PuncturedLine (plane S).cover S (PathCover.point (plane S).w) A := by
  have h : L ≤ A := (le_add_of_nonneg_right (by positivity)).trans hA
  have ht : 0 ≤ A := hL.trans h
  have hv := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  apply punctured_line S _ hn ht
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · change ‖(radius S : ℂ)‖ ≤ _
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (radius_one S))]
      refine le_trans ?_ (Real.exp_le_exp.mpr hA)
      have hh := Finset.sum_le_sum (s := S) hs
      simp only [Finset.sum_const,nsmul_eq_mul] at hh
      rw [radius,Real.exp_add]
      linarith only [hh,Real.one_le_exp_iff.mpr hL,
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp (S.card:ℝ)) (Real.exp_pos L).le]
    exact (hs z hz).trans (Real.exp_le_exp.mpr h)
  intro z hz y hy he
  rcases Finset.mem_insert.mp hz with rfl|hz <;> rcases Finset.mem_insert.mp hy with rfl|hy
  · exact (he rfl).elim
  · exact hv.trans (gap S hy)
  · rw [dist_comm]; exact hv.trans (gap S hz)
  exact (Real.exp_le_exp.mpr (neg_le_neg h)).trans (hg z hz y hy he)

end FreeMark

end
end ZilberPink.Energy.Characters
