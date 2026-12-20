import ZilberPink.FrickeIdealResidual
import ZilberPink.FrickeIdealConnected

/-!
# The remaining rank-six test requires disconnected algebraic monodromy
-/

namespace ZilberPink.Fuchsian

open Coordinates Matrix Module Set FrickeIdeal AffineLine
open scoped Matrix.Norms.Elementwise
noncomputable section

local notation "P" => Fricke.points

theorem ArithmeticConnection.three_point_connected_ideals {r : ℕ} {V : Variation (model P) r} {x : Space P}
    (D : V.MonodromySplit (smooth P) x) (hx : IsAlgebraic ℚ (planePoint x).val)
    (hc : IsPreconnected (V.algebraicMonodromy x))
    (hd : ∀ J : LieIdeal ℂ (D.movingLie ℂ), IsAtom J → finrank ℂ (D.idealCoordinates J) ≤ 7) :
    ArithmeticConnection V :=
  three_point_ideals D x hx (fun J hj => ⟨hd J hj,preserves_of_preconnected D J hj hc⟩)

theorem ThreePointResidualTest.disconnected {r : ℕ} {x : Space P} {W : Variation (model P) r}
    (h : ThreePointResidualTest x W) (hr : r ≤ 7) :
    ¬ IsPreconnected (W.algebraicMonodromy x) := by
  obtain ⟨s,V,D,rfl,he,hn⟩ := h.2.2
  have := eq_of_heq he
  subst W
  intro hc
  apply hn
  intro J hj
  have hd := (D.idealCoordinates J).finrank_le
  rw [finrank_pi,Fintype.card_fin] at hd
  refine ⟨hd.trans hr,fun e he => ?_⟩
  exact preserves_on_connected D J hj hc (GroupRigidity.monodromy_preserves_bracket D x)
    (D.moving.variation.rational_algebraicMonodromy x).one_mem (mem_matrixClosure _ he)

end
end ZilberPink.Fuchsian
