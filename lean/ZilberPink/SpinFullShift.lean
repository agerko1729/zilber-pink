import ZilberPink.ModularDescentTate
import ZilberPink.GradingLieDimension
import ZilberPink.RankThreeFlag
import ZilberPink.PeriodDomain

/-!
# Tate shifts preserve Hodge orbit dimensions

The circle grading and hence its rational Lie commutator rank are
unchanged. This argument also works at points with extra Hodge tensors.
-/

namespace ZilberPink.Coordinates

open Set
noncomputable section

variable {r : ℕ}

theorem TateShift.grade_eq (w : ℤ) (a : Fin r → ℤ) (m : ℤ) (B : Mat r) :
    grade (w-2*m) (TateShift.label a m) B = grade w a B := by
  have he (j : Fin r) : 2*TateShift.label a m j - (w-2*m) = 2*a j-w := by
    unfold TateShift.label
    omega
  simp only [grade,he]

namespace Variation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}

theorem pointOrbitRank_tateShift (V : Variation M r) (m : ℤ) (x : X) :
    (V.tateShift m).pointOrbitRank x = V.pointOrbitRank x := by
  have he : GradingLie.fiber (V.tateShift m) x = GradingLie.fiber V x :=
    TateShift.grade_eq V.weight V.label m (V.H x x)
  have hr := GradingLie.rank_fiber (V.tateShift m) x
  rw [he,GradingLie.rank_fiber] at hr
  omega

variable [IrreducibleSpace X]

theorem domain_tateShift (V : Variation M r) (m : ℤ) (Y : Subvariety X) :
    (V.tateShift m).data.a Y = V.data.a Y := by
  have he := (V.tateShift m).domain_isGreatest Y
  rw [funext (V.pointOrbitRank_tateShift m)] at he
  exact he.unique (V.domain_isGreatest Y)

theorem domain_one_three (V : Variation M 3) {Y : Subvariety X} (hp : 0 < V.data.p Y) :
    V.data.a Y = 1 := by
  have h := V.period_le_domain Y
  have h' := V.domain_le_one_three Y
  omega

theorem drop_three_iff (V : Variation M 3) {Y : Subvariety X} (hp : 0 < V.data.p Y)
    (m : ℤ) (x : X) :
    V.pointOrbitRank x < V.data.a Y ↔ (V.tateShift m).pointOrbitRank x = 0 := by
  rw [V.domain_one_three hp,V.pointOrbitRank_tateShift]
  have h : 0 ≤ V.pointOrbitRank x := Filtered.rank_nonneg _ _
  omega

end Variation
end
end ZilberPink.Coordinates
