import ZilberPink.RigidDataThreePoint

/-!
# Separating arithmeticity of punctures and of the connections
-/

namespace ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered

open Function Set Filter Coordinates PlaneVariation LogDegree Matrix
open PathCover PlaneFlag FrameTuple FreeCoordinates BoundaryFamily RealizedFamily GaugeFamily ArithmeticKernel
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r h l : ℕ} {d : Fin r → ℤ} {W : Slots d l → Ring h}
    {v : Vec h → Fin l → ℂ} {y : Vec (h+r*r)} {P : Finset ℂ} {x : ℂ}

namespace RigidData
local notation "k₀" => algebraicClosure ℚ ℂ
variable {b q : ℕ} {u : Vec (size d l b q+r*r)}

/-- Include arbitrary pole configurations, arbitrary auxiliary data,
and all weights. The initial marking is projected out. -/
def allEntries : Set ℂ :=
  ⋃ (r : ℕ) (d : Fin r → ℤ) (l : ℕ) (b : ℕ) (q : ℕ) (x : k₀) (i : Fin (size d l b q)),
    (fun y => base (size d l b q) r y i) ''
      {y | IsolatedPolarized (primary d l b q) (polesOf d l b q) x y}

theorem countable_allEntries : allEntries.Countable := by
  haveI : Countable k₀ :=
    ((Algebraic.countable ℚ ℂ).mono (show (k₀ : Set ℂ) ⊆ {x | IsAlgebraic ℚ x} from
      fun _ h => mem_algebraicClosure_iff.mp h)).to_subtype
  refine countable_iUnion fun r => countable_iUnion fun d => countable_iUnion fun l =>
    countable_iUnion fun b => countable_iUnion fun q => countable_iUnion fun x => countable_iUnion fun i => ?_
  refine ((countable_isolatedData (primary d l b q) (polesOf d l b q) x).image (fun s => s i)).mono ?_
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨_,⟨y,hy.1,rfl⟩,rfl⟩

theorem mem_allEntries (hx : IsAlgebraic ℚ x)
    (hu : IsolatedPolarized (primary d l b q) (polesOf d l b q) x u) (i : Fin (size d l b q)) :
    base (size d l b q) r u i ∈ allEntries := by
  simp only [allEntries,mem_iUnion,mem_image]
  exact ⟨r,d,l,b,q,⟨x,mem_algebraicClosure_iff.mpr hx⟩,i,u,hu,rfl⟩

theorem poles_subset (hP : P ∈ isolatedConfigurations) : (P : Set ℂ) ⊆ allEntries := by
  simp only [isolatedConfigurations,isolatedPunctures,mem_iUnion,mem_image] at hP
  obtain ⟨r,d,l,b,q,x,u,hu,rfl⟩ := hP
  intro z hz
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
  exact mem_allEntries (mem_algebraicClosure_iff.mp x.property) hu _

theorem entries_subset {w : ℤ} (hx : IsAlgebraic ℚ x) : entries P x w r q ⊆ allEntries := by
  intro a ha
  simp only [entries,mem_iUnion,mem_image,tuples] at ha
  obtain ⟨d,b,i,_,⟨y,hy,rfl⟩,rfl⟩ := ha
  apply mem_allEntries hx _ i
  obtain ⟨he,hi,hn,hd,B,a,Q,hV⟩ := hy
  unfold IsolatedPolarized
  dsimp only
  rw [he]
  exact ⟨hi,hn,⟨B,w,a,Q,hV⟩,hd⟩

/-- For the universal packets the two arithmetic obligations together
are equivalent to the algebraicity of a single countable set of scalars. -/
theorem allEntries_iff :
    (∀ a ∈ allEntries, IsAlgebraic ℚ a) ↔ AlgebraicIsolatedPoles ∧ ThreePointConnections := by
  constructor
  · intro h
    refine ⟨fun P hP z hz => h z (poles_subset hP hz),threePointConnections_iff_entries.mpr ?_⟩
    intro a ha
    obtain ⟨r,hr⟩ := mem_iUnion.mp ha
    exact h a (entries_subset isAlgebraic_one.neg hr)
  rintro ⟨hp,h₃⟩ a ha
  simp only [allEntries,mem_iUnion,mem_image] at ha
  obtain ⟨r,d,l,b,q,x,i,y,hy,rfl⟩ := ha
  let D := punctures (polesOf d l b q) (base _ _ y)
  have hD : D ∈ isolatedConfigurations := by
    simp only [isolatedConfigurations,isolatedPunctures,mem_iUnion,mem_image]
    exact ⟨r,d,l,b,q,x,y,hy,rfl⟩
  have ht := hp D hD
  obtain ⟨hi,hn,⟨B,w,a,Q,hx,V,R,_⟩,hd⟩ := hy
  exact (hi.connection_iff hx ht (fun _ hu => fixed_polesOf ht rfl hu) hd hn R).mp (h₃.arithmetic ht V) i

end RigidData

end
end ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered
