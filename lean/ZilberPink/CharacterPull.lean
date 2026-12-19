import ZilberPink.CharacterStabilizer

/-!
# Functoriality of the geometric character cover
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

namespace Family
variable {B C A : Type} [TopologicalSpace B] [TopologicalSpace C]
    {q : ℕ} (D : Family B q) (f : C(C,B))

def pull : Family C q where
  X x := D.X (f x)
  basepoint := D.basepoint.comp f.continuous
  sites x := D.sites (f x)
  cover x := D.cover _
  branch x y := D.branch (f x) (f y)
  center x := D.center _
  local_branch x := by
    filter_upwards [(f.continuous.tendsto x).eventually (D.local_branch _)] with y hy
    exact ⟨hy.1.comp f.continuous.continuousAt,hy.2⟩

theorem pull_loops (x y : C) (h : y ∈ ((D.pull f).chart x).patch) (k : f y ∈ (D.chart (f x)).patch) :
    (((D.pull f).chart x).e y h).loops = ((D.chart (f x)).e (f y) k).loops := by
  let E := (D.pull f).chart x
  let Z := D.chart (f x)
  refine Change.loops_eq_of_small (E.isSmall _ h) (Z.isSmall _ k) ?_
  intro p hp
  rw [← (D.pull f).cover] at hp
  obtain ⟨i,rfl⟩ := hp
  exact (E.values y h i).trans (Z.values _ k i).symm

def forward (a : ((D.pull f).sheets A).Total) : (D.sheets A).Total :=
  ⟨f a.proj,a.label⟩

theorem continuous_forward : Continuous (D.forward (A := A) f) := by
  refine continuous_def.mpr fun S hS a ha => ?_
  have h := hS (D.forward f a) ha
  have h' := ((D.chart (f a.proj)).opened.eventually_mem (D.chart (f a.proj)).mem).and h
  filter_upwards [(f.continuous.tendsto a.proj).eventually h'] with y hy k
  have he := D.pull_loops f a.proj y k hy.1
  change (⟨f y,transfer _ a.label⟩ : (D.sheets A).Total) ∈ S
  rw [he]
  exact hy.2 _

theorem forward_reached (b : ((D.pull f).sheets A).Total) (x : C) :
    ((D.pull f).sheets A).reached b x ⊆ (D.sheets A).reached (D.forward f b) (f x) :=
  fun _ ha => ⟨ha.some.map (D.continuous_forward f)⟩

end Family

end
end ZilberPink.Energy.Characters
