import ZilberPink.SpinFieldDiagonal
import ZilberPink.SpinFieldCritical

/-!
# A rational matching at a transcendental site persists along the diagonal
-/

namespace ZilberPink.Fuchsian.SpinSquare.PointField

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open AffineLine PlaneVariation
variable {P : Finset ℂ} {V : Variation (model P) 3} {W : Variation (model P) 3}
    {i : Space P} {k : Space P} {A A' : ℂ → Mat 3} {C : Realization V A} {C' : Realization W A'}
    {j l : Fin 3} {s t x y : ℂ} {R : RationalChange 3}

open Infinitesimal
variable {δ : ArithmeticDerivation} {B B' : ℂ → Mat 3}

theorem match_near (h : Good C j) (h' : Good C' l) (hn : ¬ IsAlgebraic ℚ (coord i))
    (hR : Cross.Similarity (V.Q i) (W.Q i) R)
    (he : Cross.Match (ray C j i) (ray C' l i) R.l (coord i) (coord i)) :
    ∀ᶠ t in 𝓝 (coord i), Cross.Match (ray C j i) (ray C' l i) R.l t t := by
  have hx := active_transcendental h.arithmetic h.adapted h.weight h.shape h.index h.moving hn
  have hy := active_transcendental h'.arithmetic h'.adapted h'.weight h'.shape h'.index h'.moving hn
  obtain ⟨Z,_,hZ,hA,g,hg,_,hh⟩ := algebraic_curve h h' hx hy hR he
  have hi : (⟨i,i⟩ : Plane.Pair P P) ∈ (Z : Set (Plane.Pair P P)) := by
    simpa only [path,hg,line_coord] using hh.self_of_nhds.2.2.1
  have hd := diagonal_of_transcendental h.sites hZ hA hi hn
  filter_upwards [hh] with t ht
  have eq : t = g t := by
    simpa only [path,coord_line ht.1,coord_line ht.2.1] using congrArg coord (hd _ ht.2.2.1)
  rw [←eq] at ht
  exact ht.2.2.2

end
end ZilberPink.Fuchsian.SpinSquare.PointField
