import ZilberPink.SpinFieldCurveCover
import ZilberPink.SpinFieldParallel

/-!
# Arithmetic points on the special curve carrying a regular matching germ
-/

namespace ZilberPink.Fuchsian.SpinSquare.PointField

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open AffineLine PlaneVariation
variable {P Q : Finset ℂ} {V : Variation (model P) 3} {W : Variation (model Q) 3}
    {i : Space P} {k : Space Q} {A A' : ℂ → Mat 3} {C : Realization V A} {C' : Realization W A'}
    {j l : Fin 3} {s t x y : ℂ} {R : RationalChange 3}

open Infinitesimal
variable {δ : ArithmeticDerivation} {B B' : ℂ → Mat 3}

open Plane

def path (P Q : Finset ℂ) (g : ℂ → ℂ) (u : ℂ) : Pair P Q := ⟨line P u,line Q (g u)⟩

theorem path_analytic {g : ℂ → ℂ} (hg : AnalyticAt ℂ g x) (hx : x ∉ P) (hy : g x ∉ Q) :
    AnalyticAt ℂ (coords ∘ path P Q g) x := by
  have ha : AnalyticAt ℂ (fun t => ![t,g t]) x := by
    apply analyticAt_pi_iff.mpr
    intro u
    fin_cases u
    · exact analyticAt_id
    exact hg
  apply ha.congr
  filter_upwards [(PathCover.isOpen_punctured P).eventually_mem hx,
    hg.continuousAt.eventually ((PathCover.isOpen_punctured Q).eventually_mem hy)] with u hu hv
  simp only [Function.comp_apply,coords,path,coord_line hu,coord_line hv]

theorem proper_special_cover {E : ModelObj} {r : ℕ} (T : Variation E.M r) {u : E.X}
    (hu : T.dimPointLie u ≠ T.data.g (whole E.X)) :
    u ∈ locus {Z ∈ T.data.special | Z ≠ whole E.X} := by
  letI := E.M.t1
  obtain ⟨Z,hZ,hx,hg⟩ := T.exists_special_above E.smooth.1 (point u)
  obtain ⟨z,hz,he⟩ := (T.group_isGreatest (point u)).1
  have he' : z = u := hz
  rw [he'] at he
  have hn : Z ≠ whole E.X := fun h => hu (he.trans (hg.symm.trans (congrArg T.data.g h)))
  exact mem_iUnion₂.mpr ⟨Z,⟨hZ,hn⟩,hx (mem_singleton u)⟩

theorem matching_curve (h : Good C j) (h' : Good C' l)
    (hx : ∀ᶠ t in 𝓝 x, Active C i j t) (hy : ∀ᶠ t in 𝓝 y, Active C' k l t)
    (hR : Cross.Similarity (V.Q i) (W.Q k) R) (he : Cross.Match (ray C j i) (ray C' l k) R.l x y) :
    ∃ Z ∈ (Cross.paired V W h.weight h'.weight).data.special, Z ≠ whole _ ∧
      ∃ g : ℂ → ℂ, g x = y ∧ AnalyticAt ℂ g x ∧ ∀ᶠ t in 𝓝 x,
        t ∉ P ∧ g t ∉ Q ∧ path P Q g t ∈ (Z : Set (Pair P Q)) ∧
          Cross.Match (ray C j i) (ray C' l k) R.l t (g t) ∧ (IsAlgebraic ℚ t → IsAlgebraic ℚ (g t)) := by
  obtain ⟨g,hg,ha,hm⟩ := Cross.exists_match hx.self_of_nhds.ray hy.self_of_nhds.ray hR he
  let T := Cross.paired V W h.weight h'.weight
  let E := (ThreePointOptima.base P).product (ThreePointOptima.base Q)
  let S := {Z ∈ T.data.special | Z ≠ whole (Pair P Q)}
  have hS : S.Countable := (T.countable_special_smooth E.smooth (T.closedTransported E.smooth)).mono
    (fun _ hz => hz.1)
  have ht : Tendsto g (𝓝 x) (𝓝 y) := by simpa only [hg] using ha.continuousAt.tendsto
  have hu := hx.eventually_nhds.and ((ht.eventually hy.eventually_nhds).and hm)
  have hv : ∀ᶠ t in 𝓝 x, path P Q g t ∈ locus S := hu.mono fun t h₀ =>
    proper_special_cover (E:=E) T (Cross.not_max h.weight h'.weight h₀.1 h₀.2.1.self_of_nhds hR h₀.2.2)
  obtain ⟨Z,hZ,hc⟩ := germ_cover hS (path_analytic ha hx.self_of_nhds.marked.1 (hg.symm ▸ hy.self_of_nhds.marked.1)) hv
  refine ⟨Z,hZ.1,hZ.2,g,hg,ha,?_⟩
  filter_upwards [hu,hc] with u ht' ht''
  exact ⟨ht'.1.self_of_nhds.marked.1,ht'.2.1.self_of_nhds.marked.1,ht'',ht'.2.2,
    parameter_algebraic h h' ht'.1 ht'.2.1 hR ht'.2.2⟩

end
end ZilberPink.Fuchsian.SpinSquare.PointField
