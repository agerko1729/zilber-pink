import ZilberPink.CharacterMarkedSubset
import ZilberPink.CharacterRootNearby
import ZilberPink.ParameterSliceCost

/-!
# Small systems through a nearby positive trace with prescribed section
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Separation Polynomial
namespace Equation

/-- The curve, equations, local labels and center may all vary with the precision. -/
theorem eventually_fixed_marked {l : Filter ℕ} {u k : ℕ → ℕ} (q r n : ℕ) (hq : 0 < q)
    (hu : Tendsto u l atTop) (hk : Subpower l k u)
    {X : Plane} {χ : X.G → ℤ} (hχ : Positive X r χ) (ha : TraceOver X r χ) :
    ∀ᶠ i in l, ∀ (P : Finset ℂ) (S : System P n) (b : S.graph) (s : ℕ)
      (L : S.Labels b s) (D : Family (S.Curve b) q)
      (c : (D.sheets ℤ).Total) (T : Finset ℂ),
      (∀ j, SmallEquation (k i) (S.p j)) → P.Nonempty → T.card ≤ k i →
      (∀ z ∈ T, Clearing (k i) (k i) z) → P ⊆ deleted S.p T →
      Clearing (k i) (k i) (S.toLine b c.proj).val → NearTrace X χ (D.X c.proj) c.label →
      L.MarkedSubset D →
      D.stabilizer (D.reduced (u i) c) = ⊤ → D.stabilizer c = ⊤ := by
  obtain ⟨t,ht⟩ := uniform_near hχ ha
  have hh := eventual_budget q r n hu (hk.max (subpower_const hu t))
  filter_upwards [hh] with i hi P S b s L D c T hp hn hT hs hP hw hx hL hf
  obtain ⟨hpos,htr,he,hv⟩ := ht _ _ hx
  have hb := le_max_left (k i) t
  have hc : (t:ℝ) ≤ (max (k i) t : ℕ) := by exact_mod_cast le_max_right (k i) t
  exact L.fixed_of_markedSubset D hL hq hn (fun j => (hp j).mono hb) (hT.trans hb)
    (fun z hz => (hs z hz).mono hb hb) hP hi c (hw.mono hb hb) hpos htr (he.trans hc) (hv.trans hc) hf

end Equation

end
end ZilberPink.Energy.Characters
