import ZilberPink.PermutedSpinAtoms
import ZilberPink.PermutedSpinMotion

/-! Ordinary conjugate traces with arbitrarily many rational ternary ideals. -/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open AffineLine Module ScottMotion PathCover Infinitesimal.Equations.Filtered
variable {r : ℕ} {P : Finset ℂ} {V : Variation (model P) r} {z : Space P}
variable (D : V.MonodromySplit (smooth P) z)

def TernaryIdeals : Prop :=
  ∀ J : LieIdeal ℂ (D.movingLie ℂ), IsAtom J →
    finrank ℂ (D.idealCoordinates J) = 3 ∧ Defined (D.idealCoordinates J)

theorem exists_ternary_blocks (h : TernaryIdeals D) :
    ∃ (n : ℕ) (K : Blocks D.moving.variation (Fin n)), ∀ j, ∃ J, IsAtom J ∧ Supported D J (K.part j) := by
  obtain ⟨n,J,hJ,ht,ho⟩ := FrickeIdeal.ideal_decomposition D
  have hd (j) := (h _ (hJ j)).1
  choose L hL using fun j => exists_supported_of_finrank D (J j) (hd j) (h _ (hJ j)).2
  have hz (j k : Fin n) (hjk : j ≠ k) (u : Vec D.s) (hu : u ∈ D.idealCoordinates (J k)) :
      (L j).proj.q.mulVec u = 0 := by
    apply (hL j).kills
    apply (J j).mem_killingCompl.mpr
    intro v hv
    obtain ⟨w,rfl⟩ := (D.movingLieEquiv ℂ).surjective v
    change killingForm ℂ (D.movingLie ℂ) (D.movingLieEquiv ℂ w) (D.movingLieEquiv ℂ u) = 0
    rw [← D.killing_eq]
    exact ho j k hjk w hv u hu
  have hi (j k : Fin n) (hjk : j ≠ k) : (L j).proj.q * (L k).proj.sectionMap = 0 := by
    refine Matrix.ext_iff_mulVec.mpr fun u => ?_
    rw [←mulVec_mulVec,hz j k hjk _ ((hL k).lands u),zero_mulVec]
  let T := ∑ j, (L j).proj.sectionMap * (L j).proj.q
  have hv (k : Fin n) (v : Vec D.s) (hv : v ∈ D.idealCoordinates (J k)) : T.mulVec v = v := by
    rw [show T = ∑ j, (L j).proj.sectionMap * (L j).proj.q from rfl,sum_mulVec,Finset.sum_eq_single k]
    · rw [←mulVec_mulVec,(hL k).fixes hv]
    · intro j _ hj
      rw [←mulVec_mulVec,hz j k hj v hv,mulVec_zero]
    simp
  have he : T = 1 := by
    refine Matrix.ext_iff_mulVec.mpr fun v => ?_
    rw [one_mulVec]
    exact Submodule.iSup_induction (motive:=fun v => T.mulVec v = v) (fun j => D.idealCoordinates (J j))
      (show v ∈ ⨆ j, D.idealCoordinates (J j) by rw [ht];trivial) hv T.mulVec_zero
      (fun x y hx hy => by dsimp only at hx hy ⊢; rw [mulVec_add,hx,hy])
  have hc : ∀ i i' x (hi : x ∈ D.moving.variation.patch i) (hi' : x ∈ D.moving.variation.patch i') k,
      ∃ j e, (L j).Identifies (L k) (D.moving.variation.transition hi' hi) e := by
    intro i i' x hi hi' k
    obtain ⟨j,hj⟩ := exists_source_atom D (J k) J hJ ht (transition_bracket D hi' hi) (hJ k)
    exact ⟨j,(hL j).identifies (hL k) hi' hi ((hd j).trans (hd k).symm) hj⟩
  exact ⟨n,⟨L,hi,he,hc⟩,fun j => ⟨J j,hJ j,hL j⟩⟩

theorem omits_ternary (h : TernaryIdeals D) (w : punctured P) : OmitsDisks V w := by
  obtain ⟨n,K,hK⟩ := exists_ternary_blocks D h
  exact omits_of_blocks D K hK w

theorem integral_spectra_ternary (h : TernaryIdeals D) {A : ℂ → Mat r} (C : Realization V A)
    (hA : LogarithmicEnds P A) : IntegralSpectra P A := by
  obtain ⟨n,K,hK⟩ := exists_ternary_blocks D h
  exact spectra_of_blocks D K hK C hA

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
