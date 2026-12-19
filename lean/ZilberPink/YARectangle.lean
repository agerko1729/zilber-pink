import ZilberPink.YACongruence
import ZilberPink.YYTraceVolumes
import ZilberPink.YYSelectedVolumes

/-!
# The comparison still needed on growing digit bands

This reduction works on sequences of potential discrepancies. The
two geometric bounds apply separately to the reference and comparison
laws. Their common squared distance is deduced from oriented tests.
-/

namespace ZilberPink.Trace
open Filter Topology Entropy Transport
noncomputable section

variable {I : Type*}

/-- The geometric part of the rectangle experiment in signal units,
at the fixed amplitudes of §2.2. `C` includes all common corrections. -/
def RectangleBounds (l : Filter I) (r : I → ℝ) (s : I → ℕ) (entropy : I → ℝ) : Prop :=
  ∃ (M : ℕ → Mesh) (P Q : I → Segments) (C : I → ℝ),
    Exhausts M ∧ VolumeAgreement l M P Q ∧
    (∀ b, SmallTails l fun i => (P i).endpoints b) ∧
    (∀ b, SmallTails l fun i => (Q i).endpoints b) ∧
    SmallTails l (fun i => (P i).midpoints) ∧ SmallTails l (fun i => (Q i).midpoints) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, 2 * entropy i / r i ≤ (P i).midpoints.second - C i + ε) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
      (Q i).midpoints.second - C i ≤ (s i : ℝ) / r i * Real.log 2 + ε)

namespace Markings
variable {W F H D T Γ : Type*} [Group W] [Group F] [TopologicalSpace F] [Group Γ]
  [Fintype D] [DecidableEq D] [Fintype H] [Fintype T] (M : Markings W F H D T Γ)
  {G : I → Type*} [∀ i, Group (G i)] (p : ∀ i, G i →* M.kernel) (x : M.State)

/-- A potential discrepancy within the precision and index budgets. -/
def Candidate (a : W) (s q : I → ℕ) (i : I) (g : G i) (t : ℕ) : Prop :=
  let c := (gram (M.ordinary x) M.w M.b).det.valuation
  let L := Fintype.card H * Fintype.card D ^ 2 + Fintype.card D
  1 ≤ s i ∧ s i ≤ t ∧ t ≤ max (s i) (q i) + c ∧
    coefficient (M.ordinary (p i g • x)) M.e a ≠ coefficient (M.ordinary x) M.e a ∧
    (coefficient (M.ordinary (p i g • x)) M.e a - coefficient (M.ordinary x) M.e a).valuation = t ∧
    (M.stabilizer (p i) x (t + s i)).index ≤ 2 ^ (L * (c + 2 * s i))

/-- If one can realize the rectangle estimates at the translated
markings of all such discrepancies then every large-scale group fixes
the full reduced system. This is a conditional theorem. -/
theorem eventual_congruence_of_rectangles (l : Filter I)
    (hd : (gram (M.ordinary x) M.w M.b).det ≠ 0)
    (hint : ∀ a ∈ tests M.u M.w, ∃ c : ℤ, coefficient (M.ordinary x) M.e a = c)
    (s q : I → ℕ) (r : I → ℝ) (hr : Tendsto r l atTop) (δ : ℝ) (hδ : 0 < δ)
    (hlarge : ∀ᶠ i in l, 1 ≤ s i ∧ δ * r i ≤ (s i : ℝ))
    (hcomp : ∀ a ∈ tests M.u M.w, ∀ v : Ultrafilter I, (v : Filter I) ≤ l →
      ∀ (g : ∀ i, G i) (t : I → ℕ),
      (∀ᶠ i in (v : Filter I), M.Candidate p x a s q i (g i) (t i)) →
      RectangleBounds v r s (fun i =>
        gateEntropy (markedGate (M.ordinary (p i (g i) • x)) a (t i) (s i)))) :
    ∀ᶠ i in l, ∀ g : G i, M.level (q i) (p i g • x) = M.level (q i) x := by
  classical
  apply M.eventual_congruence_of_gateEntropy p x l hd hint s q r hr δ hδ hlarge
  dsimp only
  intro a ha ε _
  obtain ⟨c,hc⟩ := hint a ha
  have hgood : ∀ᶠ i in l, ¬∃ g t, M.Candidate p x a s q i g t := by
    apply mem_iff_ultrafilter.mpr
    intro v hv
    change ∀ᶠ i in (v : Filter I), ¬∃ g t, M.Candidate p x a s q i g t
    by_contra hb
    have hbad : ∀ᶠ i in (v : Filter I), ∃ g t, M.Candidate p x a s q i g t :=
      ((not_eventually.mp hb).mono fun _ hi => not_not.mp hi).eventually
    have hex (i : I) : ∃ (g : G i) (t : ℕ),
        (∃ g' t', M.Candidate p x a s q i g' t') → M.Candidate p x a s q i g t := by
      by_cases hi : ∃ g' t', M.Candidate p x a s q i g' t'
      · obtain ⟨g,t,ht⟩ := hi
        exact ⟨g,t,fun _ => ht⟩
      · exact ⟨1,0,fun h => (hi h).elim⟩
    choose g t he using hex
    have hw := hbad.mono (fun i hi => he i hi)
    obtain ⟨N,P,Q,C,hN,hv',hP,hQ,hp,hq,hl,hu⟩ := hcomp a ha v hv g t hw
    have hr' := hr.mono_left hv
    have hlim := vanishing_ratio_of_volumeTests (Y := fun i => M.ordinary (p i (g i) • x))
      (s := s) (t := t) hc (hw.mono fun _ hi => ⟨hi.1,hi.2.1,hi.2.2.2.1,hi.2.2.2.2.1⟩)
      hr' hN hv' hP hQ hp hq C hl hu
    obtain ⟨i,hi,hr₀,hℓ⟩ := ((hlarge.filter_mono hv).and
      ((hr'.eventually (eventually_gt_atTop 0)).and (hlim.eventually (gt_mem_nhds hδ)))).exists
    exact (not_lt_of_ge hi.2) ((div_lt_iff₀ hr₀).mp hℓ)
  filter_upwards [hgood] with i hi g t hs ht hu hdiff hval hindex
  exact (hi ⟨g,t,hs,ht,hu,hdiff,hval,hindex⟩).elim

end Markings
end
end ZilberPink.Trace
