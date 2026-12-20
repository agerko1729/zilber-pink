import ZilberPink.LowFamilyReference

/-!
# A single marking on nearby fibers and at the limit
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates PathCover Fuchsian Fuchsian.Infinitesimal

namespace Family

variable {B : Type} [TopologicalSpace B] {q r : ℕ} (D : Family B q) {x y : B}

open BoundaryFamily Equations.Filtered AffineLine
variable {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {b c d : (D.sheets (Mat r)).Total} {S : Set (Path (D.X b.proj).w (D.X b.proj).w)}

variable {L : Mat r}

theorem aligned_self (b : (D.sheets (Mat r)).Total) (S : Set (Path (D.X b.proj).w (D.X b.proj).w)) :
    D.aligned b b S (Change.refl _) :=
  ⟨fun g => by rw [Change.loops_refl];rfl,fun _ _ _ => rfl⟩

/-- A point in the closure need not itself have a variation.
Choose one nearby witness, from which to mark every other
approaching fiber by the same finite set of paths. -/
theorem nearby_member {A : Set (D.sheets (Mat r)).Total} (hA : A ⊆ D.possible w a Q) (hm : D.stationary) (hb : b ∈ closure A) :
    ∃ (c : (D.sheets (Mat r)).Total) (V : Variation (model (D.X c.proj).P) r)
      (S : Set (Path (D.X c.proj).w (D.X c.proj).w)) (e : Change (D.X c.proj) (D.X b.proj)),
      c ∈ A ∧ D.represents c w a Q V ∧ S.Finite ∧ Generates S ∧ D.aligned c b S e ∧
        (D.sites b.proj : Fin q → ℂ) ∈ closure {u | Carries V (D.X c.proj).w S (Finset.univ.image u)} := by
  obtain ⟨S,hs,hg⟩ := exists_generating_loops (D.X b.proj).P (D.X b.proj).w
  have ht := D.near_aligned (b := b) hm hs
  obtain ⟨c,⟨e,he⟩,hc⟩ := mem_closure_iff_nhds.mp hb _ ht
  obtain ⟨V,hv⟩ := hA hc
  refine ⟨c,V,e.onPath '' S,e.symm.trans (Change.refl _),hc,hv,hs.image _,hg.change e,
    D.aligned_change he (D.aligned_self b S),mem_closure_iff_nhds.mpr ?_⟩
  intro T hT
  have hn := ht.and ((D.poles_near b).and ((D.poles_tendsto b).eventually hT))
  obtain ⟨d,⟨⟨f,hf⟩,hd,ht⟩,ha⟩ := mem_closure_iff_nhds.mp hb _ hn
  refine ⟨D.branch b.proj d.proj,ht,?_⟩
  change Carries V (D.X c.proj).w _ _
  rw [hd]
  exact (D.possible_iff_carries hm (hg.change e) (D.aligned_change he hf) hv).mp (hA ha)

theorem nearby_witness (hm : D.stationary) (hb : b ∈ closure (D.supported w a Q L)) :
    ∃ (c : (D.sheets (Mat r)).Total) (V : Variation (model (D.X c.proj).P) r)
      (S : Set (Path (D.X c.proj).w (D.X c.proj).w)) (e : Change (D.X c.proj) (D.X b.proj)),
      c ∈ D.supported w a Q L ∧ D.represents c w a Q V ∧ S.Finite ∧ Generates S ∧ D.aligned c b S e ∧
        (D.sites b.proj : Fin q → ℂ) ∈ closure {u | Carries V (D.X c.proj).w S (Finset.univ.image u)} :=
  D.nearby_member (fun _ h => h.1) hm hb

end Family
end
end ZilberPink.Energy.Characters
