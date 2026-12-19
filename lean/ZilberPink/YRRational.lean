import ZilberPink.YRVariation
import ZilberPink.PointCentralizer
import ZilberPink.NGComplex
import ZilberPink.GenericMarking

/-!
# Rational endomorphisms of a flag germ

A rational automorphism preserving the filtration preserves
the opposite filtration by conjugation. The resulting
commutation with the tori gives a rational containment
test for the generic group.
-/

namespace ZilberPink.Coordinates

open Set

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {B : Mat r} {Q : Matrix (Fin r) (Fin r) ℚ}

theorem RationalChange.commute_torus_of_parabolic (e : RationalChange r) (hB : Polarized w a Q B)
    (h : e.l ∈ parabolic a B) (z : ℂ) : Commute (torusOperator w a B z) e.l := by
  have hp (p) : piece a (e.l * B) p ⊆ piece a B p := by
    rw [show piece a (e.l * B) p = e.l.mulVec '' piece a B p from columnSpace_mul ..]
    rintro _ ⟨v,hv,rfl⟩
    rw [hB.piece_iff_steps] at hv ⊢
    rw [e.star_mulVec_l]
    exact ⟨h _ v hv.1, h _ _ hv.2⟩
  have hd : (e.l * B).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero e.det_left_ne_zero hB.basis
  have he : torusOperator w a B z = torusOperator w a (e.l * B) z := by
    let s := fun p : ℤ => z ^ p * (star z) ^ (w - p)
    have ha := (torusOperator_iff w a B hB.basis z _).mp rfl
    apply (torusOperator_iff w a (e.l * B) hd z _).mpr
    simp only [mul_assoc] at ha ⊢
    exact (column_action_iff a (e.l * B) _ s).mpr fun p v hv =>
      (column_action_iff a B _ s).mp ha p v (hp p hv)
  apply (e.act_eq_self_iff_commute _).mp
  calc
    e.act (torusOperator w a B z) = torusOperator w a (e.l * B) z := by
      simp only [RationalChange.act, torusOperator, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv e.lv, mul_assoc]
    _ = _ := he.symm

theorem RationalChange.commute_pointGroup_of_parabolic (e : RationalChange r) (hB : Polarized w a Q B)
    (h : e.l ∈ parabolic a B) {T : Mat r} (ht : T ∈ pointGroup w a B) : Commute T e.l := by
  have hG := (rational_GL (r := r)).centralizer {e}
  have ha : hodgeTorus w a B ⊆ {T ∈ {g : Mat r | g.det ≠ 0} | ∀ b ∈ ({e} : Set _), Commute T b.l} := by
    intro S hS
    refine ⟨torus_invertible w a B hB.basis hS, ?_⟩
    intro b hb
    have hbe : b = e := hb
    subst b
    obtain ⟨v,_,he⟩ := hS
    rw [(torusOperator_iff w a B hB.basis v S).mpr he]
    exact e.commute_torus_of_parabolic hB h v
  exact (pointGroup_le _ _ _ hG ha ht).2 e (mem_singleton e)

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {z : X}

theorem Variation.commute_genericGroup_of_flatFlagGerm (hs : M.Smooth) (e : RationalChange r)
    (h : V.FlatFlagGerm z z e.l) {T : Mat r} (ht : T ∈ V.genericGroup z) : Commute T e.l := by
  have hg : V.GroupGerm (whole X) z {T | Commute T e.l} z := by
    apply ((V.openPatch z z (V.covers z)).and h).mono
    rintro x ⟨hx,he⟩ _
    exact ⟨hx, fun _ ht => e.commute_pointGroup_of_parabolic (V.polarized z x hx) he ht⟩
  exact V.genericGroup_subset_of_germ hs hg ht

end ZilberPink.Coordinates
