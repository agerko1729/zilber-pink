import ZilberPink.CharacterRootImage
import ZilberPink.DirichletIterationSign

/-!
# From a fixed reduction to finite integral trace orbit on the image of a small curve
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Separation Polynomial
namespace Equation

namespace System.Labels
variable {P : Finset ℂ} {n q : ℕ} {S : System P n} {b : S.graph}
    (L : S.Labels b q) (c : (L.family.sheets ℤ).Total)

theorem fixed_of_small {m r k : ℕ} (hq : 0 < q) (hm : UniformAt (budget q r n k) m)
    (a : L.SmallTest c r k)
    (hf : L.family.stabilizer (L.family.reduced m c) = ⊤) : L.family.stabilizer c = ⊤ := by
  obtain ⟨T,hT,ht,he⟩ := a.extra
  exact L.fixed hq a.nonempty a.small hT ht he hm c a.parameter a.positive a.integral a.initial a.inverse hf
    (L.family.reciprocalSign (S.component b).1 (L.branches hq) c a.positive)

end System.Labels

theorem eventually_fixed_of_small {l : Filter ℕ} {u k : ℕ → ℕ} (q r n : ℕ) (hq : 0 < q)
    (hu : Tendsto u l atTop) (hk : Subpower l k u) :
    ∀ᶠ i in l, ∀ (P : Finset ℂ) (S : System P n) (b : S.graph) (L : S.Labels b q)
      (c : (L.family.sheets ℤ).Total), L.SmallTest c r (k i) →
      L.family.stabilizer (L.family.reduced (u i) c) = ⊤ → L.family.stabilizer c = ⊤ := by
  filter_upwards [eventual_budget q r n hu hk] with i hi P S b L c ha hf
  exact L.fixed_of_small c hq hi ha hf

/-- The curve, equations, local labels and center may all vary with the precision. -/
theorem eventually_fixed_of_nearTrace {l : Filter ℕ} {u k : ℕ → ℕ} (q r n : ℕ) (hq : 0 < q)
    (hu : Tendsto u l atTop) (hk : Subpower l k u)
    {X : Plane} {χ : X.G → ℤ} (hχ : Positive X r χ) (ha : TraceOver X r χ) :
    ∀ᶠ i in l, ∀ (P : Finset ℂ) (S : System P n) (b : S.graph) (L : S.Labels b q)
      (c : (L.family.sheets ℤ).Total) (T : Finset ℂ),
      (∀ j, SmallEquation (k i) (S.p j)) → P.Nonempty → T.card ≤ k i →
      (∀ z ∈ T, Clearing (k i) (k i) z) → P ⊆ deleted S.p T →
      Clearing (k i) (k i) (S.toLine b c.proj).val → NearTrace X χ (L.family.X c.proj) c.label →
      L.family.stabilizer (L.family.reduced (u i) c) = ⊤ → L.family.stabilizer c = ⊤ := by
  obtain ⟨t,ht⟩ := uniform_near hχ ha
  have hh := eventually_fixed_of_small q r n hq hu (hk.max (subpower_const hu t))
  filter_upwards [hh] with i hi P S b L c T hp hn hT hs hP hw hx hf
  obtain ⟨hpos,htr,he,hv⟩ := ht _ _ hx
  have hb := le_max_left (k i) t
  have hc : (t:ℝ) ≤ (max (k i) t : ℕ) := by exact_mod_cast le_max_right (k i) t
  refine hi P S b L c ?_ hf
  exact ⟨hn,fun j => (hp j).mono hb,⟨T,hT.trans hb,fun z hz => (hs z hz).mono hb hb,hP⟩,
    hw.mono hb hb,hpos,htr,he.trans hc,hv.trans hc⟩

open Coordinates

theorem eventually_finite_image {l : Filter ℕ} {u k : ℕ → ℕ} (q r n : ℕ) (hq : 0 < q)
    (hu : Tendsto u l atTop) (hk : Subpower l k u)
    {X : Plane} {χ : X.G → ℤ} (hχ : Positive X r χ) (ha : TraceOver X r χ) :
    ∀ᶠ i in l, ∀ (P : Finset ℂ) (S : System P n) (b : S.graph) (L : S.Labels b q)
      (c : (L.family.sheets ℤ).Total) (T : Finset ℂ)
      (B : ModelObj) (f : (S.curveModel b).X → B.X) (hf : (S.curveModel b).M.RegularInCharts B.M f)
      (E : Family B.M.Points q) (he : ∀ u, L.family.X ((S.points b).symm u) = E.X (hf.onPoints u)),
      (∀ j, SmallEquation (k i) (S.p j)) → P.Nonempty → T.card ≤ k i →
      (∀ z ∈ T, Clearing (k i) (k i) z) → P ⊆ deleted S.p T →
      Clearing (k i) (k i) (S.toLine b c.proj).val → NearTrace X χ (L.family.X c.proj) c.label →
      L.family.stabilizer (L.family.reduced (u i) c) = ⊤ → L.FiniteNear hf E he c := by
  filter_upwards [eventually_fixed_of_nearTrace q r n hq hu hk hχ ha] with i hi P S b L c T B f hf E he
  intro hp hn hT ht hs hx hy hb
  exact L.finiteNear_of_fixed hf E he c (hi P S b L c T hp hn hT ht hs hx hy hb)

end Equation

end
end ZilberPink.Energy.Characters
