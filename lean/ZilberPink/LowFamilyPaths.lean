import ZilberPink.CharacterTransport
import ZilberPink.FirstMonodromyPreserve

/-!
# Transport of the character sheets by changes fixing any finite collection of paths
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates PathCover Fuchsian Fuchsian.Infinitesimal

namespace Family

variable {B : Type} [TopologicalSpace B] {q r : ℕ} (D : Family B q) {x y : B}

def stationary := ∀ x y, (D.X x).w.val = (D.X y).w.val

/-- The covering trivialization need not fix the paths pointwise.
A second small motion agreeing on punctures fixes them, and
induces the same group isomorphism. -/
theorem exists_slide (hm : D.stationary) (x : B) (S : Set (Path (D.X x).w (D.X x).w)) (hs : S.Finite) :
    ∀ᶠ y in 𝓝 x, ∃ (h : y ∈ (D.chart x).patch) (e : Change (D.X x) (D.X y)),
      e.loops = ((D.chart x).e y h).loops ∧ ∀ γ ∈ S, ∀ t, (e.onPath γ t).val = (γ t).val := by
  let C := D.chart x
  let K := {(D.X x).w.val} ∪ ⋃ γ ∈ S, range (fun t => (γ t).val)
  have hc : IsClosed K := isClosed_singleton.union (hs.isClosed_biUnion fun γ _ =>
    (isCompact_range (continuous_subtype_val.comp γ.continuous)).isClosed)
  have hK : K ⊆ punctured (D.X x).P := by
    refine union_subset (singleton_subset_iff.mpr (D.X x).w.property) (iUnion₂_subset fun γ _ => ?_)
    rintro _ ⟨t,rfl⟩
    exact (γ t).property
  have hu : ∀ i, D.sites x i ∉ K := by
    intro i hi
    apply hK hi
    rw [← D.cover]
    exact mem_range_self i
  have ht := (C.continuous _ C.mem).tendsto
  rw [D.center] at ht
  filter_upwards [C.opened.mem_nhds C.mem,ht.eventually (small_slide_avoiding (D.sites x).injective hc hu)] with y hy hh
  obtain ⟨f,hf,hfix,hd⟩ := hh
  let e : Change (D.X x) (D.X y) :=
    ⟨f,D.maps x y f hf (C.cover _ hy),(hfix _ (Or.inl rfl)).trans (hm x y)⟩
  have he : e.Small := hd
  have hv : EqOn (e.trans (Change.refl (D.X y))).map (C.e y hy).map ((D.X x).P : Set ℂ) := by
    intro z hz
    rw [← D.cover] at hz
    obtain ⟨i,rfl⟩ := hz
    exact (hf i).trans (C.values _ _ _).symm
  have ha := Change.loops_coherent he (Change.small_refl _) (C.isSmall _ hy) hv
  rw [Change.loops_refl] at ha
  refine ⟨hy,e,ha.symm,fun γ hγ t => ?_⟩
  exact hfix _ (Or.inr (mem_iUnion₂.mpr ⟨γ,hγ,mem_range_self t⟩))

end Family
end
end ZilberPink.Energy.Characters
