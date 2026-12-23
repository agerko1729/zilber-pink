import ZilberPink.BoundaryCMCriterion
import ZilberPink.BoundaryCMCountable

/-!
# Boundary points whose finite coordinates agree with a simultaneous CM tuple
-/

/-!
## Removing finitely many slices from a sequence before taking its boundary
-/

namespace ZilberPink.Legendre.RealCM.Boundary

open Function Set Filter
open scoped Topology
noncomputable section

open CuspBalance Coordinates
variable {k : ℕ}

variable {A : Set (Vec k)} {s : Finset (Fin k)} {j : Fin k}

theorem hull_mono : Monotone (hull (k:=k)) := fun _ _ h _ hy p hp => hy p (fun y hY => hp y (h hY))

def trim (A : Set (Vec k)) (s : Finset (Fin k)) (T : Finset (Fin k × ℂ)) :=
  {v ∈ A | ∀ t ∈ T, flip s v t.1 ≠ t.2}

theorem avoids_trim {T : Finset (Fin k × ℂ)} (h : ∀ t ∈ T, t.1 ∈ s → t.2 ≠ 0) :
    AvoidsSlices (trim A s T) s T := by
  intro t ht
  refine ⟨h t ht,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  exact hv.1.2 t ht

theorem sample_escapes_of_frequent (v : ℕ → Sample A s j)
    (hm : Tendsto (fun n => (v n).m) atTop atTop) {T : Finset (Fin k × ℂ)}
    (ha : ∀ t ∈ T, t.1 ∈ s → t.2 ≠ 0) (he : ∃ᶠ n in atTop, ∀ t ∈ T, (v n).y t.1 ≠ t.2) :
    ∃ y ∈ hull (chart s A), y j = 0 ∧ ∀ t ∈ T, y t.1 ≠ t.2 := by
  have hv (a : ℕ) : ∃ w : Sample (trim A s T) s j, a ≤ w.m := by
    obtain ⟨n,hn,hg⟩ := (he.and_eventually (hm.eventually (eventually_ge_atTop a))).exists
    let x := v n
    exact ⟨⟨x.u,⟨x.mem.1,x.mem.2,hn⟩,x.σ,x.m,x.bound,x.principal,x.incident,x.nonzero,x.bounded⟩,hg⟩
  choose w hw using hv
  have hh : Tendsto (fun n => (w n).m) atTop atTop :=
    tendsto_atTop.mpr fun n => (eventually_ge_atTop n).mono fun a h => h.trans (hw a)
  obtain ⟨z,hz,_,hj,h⟩ := sample_escapes w hh (avoids_trim ha)
  exact ⟨z,hull_mono (chart_mono s (fun _ hx => hx.1)) hz,hj,h⟩

end
end ZilberPink.Legendre.RealCM.Boundary

/-! ## Finite coordinates at the boundary -/

namespace ZilberPink.Legendre.RealCM.Boundary

open Function Set Filter
open scoped Topology
noncomputable section

open CuspBalance Coordinates
variable {k : ℕ}

variable {A : Set (Vec k)}

/-- Prescribe any countable set of forbidden values, in chart coordinates.
If the CM tuples are infinite, one boundary point agrees with an
actual CM tuple on all finite coordinates lying in the prescribed set.
A zero on an inverted slot denotes infinity and is exempted. -/
theorem boundary_point (h : (simultaneous A).Infinite) {C : Set ℂ} (hc : C.Countable) :
    ∃ (s : Finset (Fin k)) (j : Fin k) (_ : j ∈ s) (y : Vec k), y ∈ hull (chart s A) ∧ y j = 0 ∧
      ∃ u ∈ simultaneous A, (∀ i ∈ s, jInvariant (u i) ≠ 0) ∧
        ∀ i, y i ∈ C → (i ∈ s → y i ≠ 0) → flip s (jInvariant ∘ u) i = y i := by
  classical
  obtain ⟨s,j,v,hm⟩ := sample_sequence h
  let L : Ultrafilter ℕ := Ultrafilter.of atTop
  have hl : (L : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let S := {t : Fin k × ℂ | t.2 ∈ C ∧ (t.1 ∈ s → t.2 ≠ 0) ∧ ∀ᶠ n in (L : Filter ℕ), (v n).y t.1 ≠ t.2}
  have hs' : S ⊆ (univ : Set (Fin k)) ×ˢ C := fun t ht => ⟨mem_univ _,ht.1⟩
  have hs : S.Countable := ((Set.to_countable (univ : Set (Fin k))).prod hc).mono hs'
  obtain ⟨y,hy,hj,he⟩ := avoid_countable (A:=chart s A) j hs (by
    intro T ht
    apply sample_escapes_of_frequent v hm (fun t h => (ht h).2.1)
    have hd : ∀ᶠ n in (L : Filter ℕ), ∀ t : ↥T, (v n).y t.val.1 ≠ t.val.2 :=
      eventually_all.mpr fun t => (ht t.property).2.2
    intro hn
    obtain ⟨n,h₁,h₂⟩ := (hd.and (hn.filter_mono hl)).exists
    exact h₂ (fun t hh => h₁ ⟨t,hh⟩))
  have hp : ∀ᶠ n in (L : Filter ℕ), ∀ i, y i ∈ C → (i ∈ s → y i ≠ 0) → (v n).y i = y i := by
    apply eventually_all.mpr
    intro i
    by_cases hb : y i ∈ C ∧ (i ∈ s → y i ≠ 0)
    · have ht : ∀ᶠ n in (L : Filter ℕ), (v n).y i = y i := by
        by_contra hn
        exact he (i,y i) ⟨hb.1,hb.2,Ultrafilter.eventually_not.mpr hn⟩ rfl
      exact ht.mono fun _ hh _ _ => hh
    exact Eventually.of_forall fun _ h₁ h₂ => (hb ⟨h₁,h₂⟩).elim
  obtain ⟨n,hn⟩ := hp.exists
  exact ⟨s,j,(v n).incident,y,hy,hj,(v n).u,(v n).mem,(v n).nonzero,hn⟩

end
end ZilberPink.Legendre.RealCM.Boundary
