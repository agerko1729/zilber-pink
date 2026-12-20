import ZilberPink.SpinJetActive
import ZilberPink.SpinPinNeutral
import ZilberPink.SpinInnerRemark
import ZilberPink.SpinGlobalUnique

/-!
# Existence and uniqueness modulo scalars of local corrections
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open AffineLine PlaneVariation Infinitesimal
variable {P : Finset ℂ} {V : Variation (model P) 3} {δ : ArithmeticDerivation}
    {A B : ℂ → Mat 3} {x : ℂ} {i : Space P} {j : Fin 3}
variable {C : Realization V A}

theorem exists_canonical (hw : V.weight = 0) (hp : 0 < V.data.p (whole (Space P)))
    (hr : Regular P A) (h : ∀ᶠ t in 𝓝 x, Active C i j t) (δ : ArithmeticDerivation) :
    ∃ B, Canonical C j δ B x ∧ ∀ᶠ t in 𝓝 x, SolvesAt A (arithVel δ A) B t := by
  have h₀ := h.self_of_nhds
  have hA : Motion δ 0 x A (arithVel δ A) := Drift.regular hr h₀.marked.1
  obtain ⟨_,B,_,_,hB⟩ := exists_normalized hA.left hA.right
  have hs := hB.mono fun _ ht => ht.2
  have hf := h.mono fun _ ht => ht.linear
  have ht : ∀ᶠ t in 𝓝 x, Marked V i j (C.C i) t ∧ Sample δ (C.C i) B t := by
    filter_upwards [h,hs.eventually_nhds,hf.eventually_nhds] with t ht hb hu
    exact ⟨ht.marked,Sample.of_system hr ht.marked.1 hb hu ht.det⟩
  have k := h₀.ray
  obtain ⟨E,he⟩ := exists_neutral k.polarized k.shape k.analytic k.nonzero k.highest k.moving k.null
    (k.coherent hw hp ht)
  obtain ⟨G,hg,hG⟩ := adjust_neutral he h₀.det hf hs
  exact ⟨G,⟨i,h,hg⟩,hG⟩

theorem Canonical.unique {F G : ℂ → Mat 3} (h : Canonical C j δ F x) (k : Canonical C j δ G x)
    (hf : ∀ᶠ t in 𝓝 x, SolvesAt A (arithVel δ A) F t)
    (hg : ∀ᶠ t in 𝓝 x, SolvesAt A (arithVel δ A) G t) :
    ∃ c : ℂ, F x - G x = c • (1 : Mat 3) := by
  obtain ⟨i,hi,hn⟩ := h
  obtain ⟨s,hs,hm⟩ := k
  have h₀ := hi.self_of_nhds
  have hu := hm.remark h₀.marked.1 (hs.mono fun _ ht => ht.agrees) (hi.mono fun _ ht => ht.agrees)
    (analytic_of_linear (hs.mono fun _ ht => ht.linear))
  have r := h₀.ray
  exact Neutral.unique r.polarized r.shape r.analytic r.nonzero r.highest r.moving r.null h₀.det
    (hi.mono fun _ ht => ht.linear) hn hu hf hg

theorem localCorrections (hw : V.weight = 0) (hs : Shape V.label) (hp : 0 < V.data.p (whole (Space P)))
    (hr : Regular P A) (h : FlatForm.Adapted C (fun _ => 1)) (δ : ArithmeticDerivation) :
    LocalCorrections P A (arithVel δ A) := by
  obtain ⟨j,hj⟩ := hs.top
  refine ⟨Canonical C j δ,fun _ _ _ h => h.near,?_,fun _ _ _ _ h k hf hg => h.unique k hf hg⟩
  intro t ht
  let i := AffineLine.of t ht
  exact (active_near h hw hs hj hp i).mono fun _ hu => exists_canonical hw hp hr hu δ

end
end ZilberPink.Fuchsian.SpinSquare
