import ZilberPink.BoundaryCMCriterion

/-!
# Removing finitely many slices from a sequence before taking its boundary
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
