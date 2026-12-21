import ZilberPink.ClosedFamilyPlane
import ZilberPink.SPDimension
import ZilberPink.PeriodSlicePieces
import ZilberPink.ChartPrime

/-!
# Polynomial curves in products of punctured affine lines

The Segre-coordinate calculation extends the one in
`PeriodSquarePlane` to different punctures on the two factors.
-/

namespace ZilberPink.Coordinates.DualLie

open AffineLine Set Function MvPolynomial
noncomputable section

abbrev Plane (P Q : Finset ℂ) := (model P).Product (model Q)
abbrev Poly := MvPolynomial (Fin 2) ℂ

def coords {P Q : Finset ℂ} (x : Plane P Q) : Vec 2 := ![coord x.fst,coord x.snd]

def zeros (P Q : Finset ℂ) (p : Poly) : Set (Plane P Q) := {x | eval (coords x) p = 0}

theorem closed_zeros (P Q : Finset ℂ) (p : Poly) : IsClosed (zeros P Q p) := by
  let M := (model P).segre (model Q)
  let i : Fin 2 → Fin (2*2) := ![Segre.index 1 0,Segre.index 0 1]
  let j : Fin (2*2) := Segre.index 0 0
  have hj (x : Plane P Q) : M.rep x j = 1 := by
    rw [show M.rep x j = (model P).rep x.fst 0 * (model Q).rep x.snd 0 from
      (model P).segre_rep_index (model Q) x 0 0]
    simp [model]
  have hq (x : Plane P Q) : M.chart j x ∘ i = coords x := by
    ext k
    simp only [Function.comp_apply,ProjectiveModel.chart,hj,div_one]
    fin_cases k <;> simp [i,coords,M,ProjectiveModel.segre_rep_index,model]
  simpa only [hj,ne_eq,one_ne_zero,not_false_eq_true,true_implies,eval_rename,hq,zeros] using
    M.isClosed_chart_equation j (rename i p)

theorem proper_zeros (P Q : Finset ℂ) {p : Poly} (hp : p ≠ 0) : ¬ univ ⊆ zeros P Q p := by
  intro h
  apply hp
  apply MvPolynomial.funext_set (fun _ => ((P : Set ℂ) ∪ Q)ᶜ)
    (fun _ => (P.finite_toSet.union Q.finite_toSet).infinite_compl)
  intro x hx
  let u : Plane P Q := ⟨of (x 0) (fun he => hx 0 (mem_univ _) (.inl he)),
    of (x 1) (fun he => hx 1 (mem_univ _) (.inr he))⟩
  have he : coords u = x := by ext i;fin_cases i <;> rfl
  rw [map_zero,←he]
  exact h (mem_univ u)

theorem finite_dominating_zeros (P Q : Finset ℂ) {p : Poly} (hp : p ≠ 0) :
    {Y : Subvariety (Plane P Q) | (Y : Set (Plane P Q)) ⊆ zeros P Q p ∧
      ((model P).regular_fst (model Q)).imageClosure Y = whole (Space P)}.Finite := by
  have hd : sdim (whole (Plane P Q)) = 2 := by
    rw [← (model P).productVariety_whole (model Q),(model P).sdim_productVariety,sdim_whole,sdim_whole]
    rfl
  have hs := ((model P).smooth_segre (model Q) (smooth P) (smooth Q)).1
  letI := ((model P).segre (model Q)).noetherian
  refine (finite_maximalMembers_inside (closed_zeros P Q p)).subset ?_
  rintro Y ⟨hy,hf⟩
  have he := ((model P).regular_fst (model Q)).sdim_imageClosure_le Y
  rw [hf,sdim_whole] at he
  refine ⟨hy,fun Z hZ hlt => ?_⟩
  have hne : Z ≠ whole (Plane P Q) := by
    rintro rfl
    exact proper_zeros P Q hp hZ
  have h₁ := sdim_strictMono hs hlt
  have h₂ := sdim_strictMono hs (lt_of_le_of_ne (le_whole Z) hne)
  omega

end
end ZilberPink.Coordinates.DualLie
