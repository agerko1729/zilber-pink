import ZilberPink.CharacterImageCore
import ZilberPink.CharacterRootNearby
import ZilberPink.ParameterCurveModel
import ZilberPink.DirichletHarmonicSign

/-!
# Passing the character estimate to the algebraic image of a parameter curve
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Separation Polynomial
namespace Equation

open Coordinates
namespace System.Labels
variable {P : Finset ℂ} {n q : ℕ} {S : System P n} {b : S.graph} (L : S.Labels b q)
    {B : ModelObj} {f : (S.curveModel b).X → B.X}
    (hf : (S.curveModel b).M.RegularInCharts B.M f) (E : Family B.M.Points q)
    (he : ∀ u, L.family.X ((S.points b).symm u) = E.X (hf.onPoints u))

/-- One smooth open of the image closure works for every neighborhood of the label. -/
def FiniteNear (c : (L.family.sheets ℤ).Total) : Prop :=
  ∃ R : ImageCore (A := S.curveModel b) (B := B) hf, ∀ N ∈ 𝓝 c,
    let j := (S.points b).symm
    ∃ a : ((L.family.pull (R.into j)).sheets ℤ).Total, Joined c (L.family.forward (R.into j) a) ∧
      L.family.forward (R.into j) a ∈ N ∧
      let β := (R.imageFamily E).forward R.regular.onPoints (Family.relabel (R.same j L.family E he) a)
      (((R.imageFamily E).sheets ℤ).reached β β.proj).Finite

theorem finiteNear_of_fixed (c : (L.family.sheets ℤ).Total) (hc : L.family.stabilizer c = ⊤) :
    L.FiniteNear hf E he c := by
  obtain ⟨R⟩ := exists_imageCore (A := S.curveModel b) (B := B) hf
  exact ⟨R,fun _ hN => R.finite_open (S.points b).symm L.family E he c hc hN⟩

end System.Labels

theorem eventually_finite_on_image {l : Filter ℕ} {u k : ℕ → ℕ} (q r n : ℕ) (hq : 0 < q)
    (hu : Tendsto u l atTop) (hk : Subpower l k u)
    {X : Plane} {χ : X.G → ℤ} (hχ : Positive X r χ) (ha : TraceOver X r χ) :
    ∀ᶠ i in l, ∀ (P : Finset ℂ) (S : System P n) (b : S.graph) (L : S.Labels b q)
      (c : (L.family.sheets ℤ).Total) (T : Finset ℂ)
      (B : ModelObj) (f : (S.curveModel b).X → B.X) (hf : (S.curveModel b).M.RegularInCharts B.M f)
      (E : Family B.M.Points q) (he : ∀ u, L.family.X ((S.points b).symm u) = E.X (hf.onPoints u)),
      (∀ j, SmallEquation (k i) (S.p j)) → P.Nonempty → T.card ≤ k i →
      (∀ z ∈ T, Clearing (k i) (k i) z) → P ⊆ deleted S.p T →
      Clearing (k i) (k i) (S.toLine b c.proj).val → NearTrace X χ (L.family.X c.proj) c.label →
      L.family.HasRoundHarmonic (L.branches hq) c r →
      L.family.stabilizer (L.family.reduced (u i) c) = ⊤ → L.FiniteNear hf E he c := by
  filter_upwards [eventually_fixed_near q r n hq hu hk hχ ha] with i hi P S b L c T B f hf E he
  intro hp hn hT ht hs hx hy hh hb
  exact L.finiteNear_of_fixed hf E he c (hi P S b L c T hp hn hT ht hs hx hy
    (L.family.roundSolutions_of_harmonic (L.branches hq) c hh) hb)

end Equation
end
end ZilberPink.Energy.Characters
