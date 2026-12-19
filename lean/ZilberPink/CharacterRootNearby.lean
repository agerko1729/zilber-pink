import ZilberPink.CharacterRootPrecision
import ZilberPink.CharacterEnergyNear
import ZilberPink.CharacterOpenImage

/-!
# Lifting on small root covers through points near a fixed positive trace
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Separation Polynomial
namespace Equation

theorem SmallEquation.mono {a k : ℕ} {f : Poly} (h : SmallEquation a f) (he : a ≤ k) :
    SmallEquation k f := by
  obtain ⟨hd,L,hL,N,hr,hn,ht,h⟩ := h
  exact ⟨hd.trans he,L,hL,N,hr.trans he,hn,ht.trans (Nat.pow_le_pow_right (by decide) he),
    fun i => (h i).mono he he⟩

/-- The curve, equations, local labels and center may all vary with the precision. -/
theorem eventually_fixed_near {l : Filter ℕ} {u k : ℕ → ℕ} (q r n : ℕ) (hq : 0 < q)
    (hu : Tendsto u l atTop) (hk : Subpower l k u)
    {X : Plane} {χ : X.G → ℤ} (hχ : Positive X r χ) (ha : TraceOver X r χ) :
    ∀ᶠ i in l, ∀ (P : Finset ℂ) (S : System P n) (b : S.graph) (L : S.Labels b q)
      (c : (L.family.sheets ℤ).Total) (T : Finset ℂ),
      (∀ j, SmallEquation (k i) (S.p j)) → P.Nonempty → T.card ≤ k i →
      (∀ z ∈ T, Clearing (k i) (k i) z) → P ⊆ deleted S.p T →
      Clearing (k i) (k i) (S.toLine b c.proj).val → NearTrace X χ (L.family.X c.proj) c.label →
      L.family.HasRoundSolutions (L.branches hq) c r →
      L.family.stabilizer (L.family.reduced (u i) c) = ⊤ → L.family.stabilizer c = ⊤ := by
  obtain ⟨t,ht⟩ := uniform_near hχ ha
  have hh := eventually_fixed q r n hq hu (hk.max (subpower_const hu t))
  filter_upwards [hh] with i hi P S b L c T hp hn hT hs hP hw hx hsol hf
  obtain ⟨hpos,htr,he,hv⟩ := ht _ _ hx
  have hb := le_max_left (k i) t
  have hc : (t:ℝ) ≤ (max (k i) t : ℕ) := by exact_mod_cast le_max_right (k i) t
  refine hi P S b L c ?_ hsol hf
  exact ⟨hn,fun j => (hp j).mono hb,⟨T,hT.trans hb,fun z hz => (hs z hz).mono hb hb,hP⟩,
    hw.mono hb hb,hpos,htr,he.trans hc,hv.trans hc⟩

end Equation
end
end ZilberPink.Energy.Characters
