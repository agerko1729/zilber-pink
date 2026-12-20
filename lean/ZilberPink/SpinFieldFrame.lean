import ZilberPink.SpinFieldDiscrepancy
import ZilberPink.SpinFieldGlobal
import ZilberPink.SpinFullMonodromy
import ZilberPink.MotionSpectrumFixed

/-!
# The field derivative of the highest line modulo its canonical discrepancy
-/

namespace ZilberPink.Fuchsian.SpinSquare.PointField

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
open scoped Matrix.Norms.Frobenius
open Matrix AffineLine PlaneVariation
variable {P : Finset ℂ} {V : Variation (model P) 3} {A : ℂ → Mat 3} {C : Realization V A}

open Infinitesimal
variable (C : Realization V A) (j : Fin 3)

/-- An arithmetic realization adapted to three successive Hodge lines. -/
structure Good : Prop where
  weight : V.weight = 0
  shape : Shape V.label
  moving : 0 < V.data.p (whole (Space P))
  index : V.label j = 1
  regular : Regular P A
  arithmetic : ArithmeticRegular P A
  sites : ∀ t ∈ P, IsAlgebraic ℚ t
  adapted : FlatForm.Adapted C (fun _ => 1)

def ray (i : Space P) : ℂ → Vec 3 := highColumn j (C.C i)

variable {C j} {i : Space P} {G : ℂ → Mat 3} {δ : ArithmeticDerivation}

theorem Good.full (h : Good C j) (x : Space P) : V.FullMonodromyLie (smooth P) x :=
  V.fullMonodromyLie_three (smooth P) h.weight h.moving x

theorem Good.tangent (h : Good C j) (hi : ∀ᶠ u in 𝓝 (coord i), Active C i j u)
    (hG : Canonical C j δ G (coord i)) (hg : ∀ᶠ u in 𝓝 (coord i), SolvesAt A (arithVel δ A) G u) :
    ∃ c : ℂ, δ (coord i) • deriv (ray C j i) (coord i) = δ ∘ ray C j i (coord i) +
      (discrepancy δ (C.C i) G (coord i)).mulVec (ray C j i (coord i)) + c • ray C j i (coord i) := by
  obtain ⟨B,hB,he⟩ := horizontal_correction h.weight h.shape h.moving h.index h.arithmetic h.regular h.sites h.adapted δ
  let v := highColumn j (C.C i) (coord i)
  have hm := hi.self_of_nhds
  have hv : v ∈ piece V.label (V.H i i) 1 := by
    simpa only [line_coord] using hm.ray.highest
  obtain ⟨c,hc⟩ := scalar_betti C i B G v (he _ (coord_notMem i) _ hG hg)
    (horizontal_ray C hB h.weight (h.full i) h.shape hm.ray.nonzero hv)
  refine ⟨c,?_⟩
  have hh := velocity_high j hm.linear.differentiableAt hm.det G δ
  change _ = _ + (C.bettiEnd G i).mulVec v at hh
  rwa [hc] at hh

theorem marked_neutral (hi : ∀ᶠ u in 𝓝 (coord i), Active C i j u)
    (hG : Canonical C j δ G (coord i)) :
    Neutral (V.Q i) (ray C j i) (discrepancy δ (C.C i) G) (coord i) := by
  obtain ⟨s,hs,hm⟩ := hG
  exact hm.remark (coord_notMem i) (hs.mono fun _ ht => ht.agrees) (hi.mono fun _ ht => ht.agrees)
    (analytic_of_linear (hs.mono fun _ ht => ht.linear))

theorem exists_good (hP : ∀ t ∈ P, IsAlgebraic ℚ t) (hw : V.weight = 0) (hs : Shape V.label)
    (hp : 0 < V.data.p (whole (Space P))) : ∃ (B : ℂ → Mat 3) (R : Realization V B) (k : Fin 3), Good R k := by
  let i := ClosedFamily.mark (ScottMotion.defaultMark P)
  have ha : ArithmeticConnection V :=
    (ScottMotion.arithmetic_iff_omissions hP (ScottMotion.defaultMark_algebraic P)).mpr (omits_three V _)
  have hv := HiggsGerm.endVanishing_of_full (V.fullMonodromyLie_three (smooth P) hw hp i)
  obtain ⟨B,R,hb,hl,he⟩ := ha.filtered hP hv
  obtain ⟨k,hk⟩ := hs.top
  exact ⟨B,R,k,hw,hs,hp,hk,R.regular_of_logarithmicEnds hl,hb,hP,he⟩

end
end ZilberPink.Fuchsian.SpinSquare.PointField
