import ZilberPink.ResolutionMonomial
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Lifting one approaching ultrafilter at a time
-/

namespace ZilberPink.ComplexGerms.Resolution

open Set Function Filter Coordinates
open scoped Topology
noncomputable section

theorem lift_ultra {X Y : Type} {F : Ultrafilter X} {l : Filter Y} {g : Y → X}
    (h : (F : Filter X) ≤ map g l) :
    ∃ G : Ultrafilter Y, (G : Filter Y) ≤ l ∧ map g (G : Filter Y) = (F : Filter X) := by
  letI : NeBot (l ⊓ comap g (F : Filter X)) := neBot_inf_comap_iff_map.mpr (by
    rw [inf_eq_right.mpr h]
    infer_instance)
  let G := Ultrafilter.of (l ⊓ comap g (F : Filter X))
  have hg := Ultrafilter.of_le (l ⊓ comap g (F : Filter X))
  refine ⟨G,hg.trans inf_le_left,?_⟩
  have he : Ultrafilter.map g G = F := Ultrafilter.eq_of_le (map_le_iff_le_comap.mpr (hg.trans inf_le_right))
  exact congrArg (fun u : Ultrafilter X => (u : Filter X)) he

theorem le_map_prod {X Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {F : Filter (X × Z)} {g : Y → X} {y : Y} {z : Z}
    (h₁ : map Prod.fst F ≤ map g (𝓝 y)) (h₂ : Tendsto Prod.snd F (𝓝 z)) :
    F ≤ map (fun p : Y × Z => (g p.1,p.2)) (𝓝 (y,z)) := by
  apply le_map_iff.mpr
  intro U hU
  obtain ⟨V,hV,W,hW,hsub⟩ := mem_nhds_prod_iff.mp hU
  have hv : ∀ᶠ x in F, x.1 ∈ g '' V := le_map_iff.mp h₁ _ hV
  filter_upwards [hv,h₂.eventually hW] with x hx hz
  obtain ⟨t,ht,he⟩ := hx
  exact ⟨(t,x.2),hsub ⟨ht,hz⟩,Prod.ext he rfl⟩

theorem le_map_of_section {X Y : Type} {F : Filter X} {G : Filter Y} {f : Y → X} {g : X → Y}
    (h : Tendsto g F G) (he : ∀ᶠ x in F, f (g x) = x) : F ≤ map f G := by
  apply le_map_iff.mpr
  intro U hU
  filter_upwards [h.eventually hU,he] with x hx he
  exact ⟨_,hx,he⟩

variable {E D : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup D] [NormedSpace ℂ D] {n : ℕ} {x : E} {y : D}

structure Chart (n : ℕ) (F : Filter E) (x : E) where
  g : Vec n → E
  analytic : AnalyticAt ℂ g 0
  center : g 0 = x
  lifts : F ≤ map g (𝓝 0)

variable {F : Filter E} {G : Filter D}

theorem Chart.lim (C : Chart n F x) : Tendsto C.g (𝓝 0) (𝓝 x) := by
  simpa only [C.center] using C.analytic.continuousAt.tendsto

def Chart.comp (C : Chart n G y) (f : D → E) (ha : AnalyticAt ℂ f y) (he : f y = x)
    (h : F ≤ map f G) : Chart n F x where
  g := f ∘ C.g
  analytic := ha.comp_of_eq C.analytic C.center
  center := (congrArg f C.center).trans he
  lifts := by rw [← map_map]; exact h.trans (map_mono C.lifts)

def Solved (n : ℕ) (F : Filter E) (x : E) (f : E → ℂ) : Prop :=
  ∃ C : Chart n F x, Normal (f ∘ C.g)

theorem Solved.comp {f : E → ℂ} {g : D → E} (hg : AnalyticAt ℂ g y) (he : g y = x)
    (h : F ≤ map g G) (hs : Solved n G y (f ∘ g)) : Solved n F x f := by
  obtain ⟨C,hC⟩ := hs
  exact ⟨C.comp g hg he h,hC⟩

theorem Solved.congr {f g : E → ℂ} (hs : Solved n F x f) (h : f =ᶠ[𝓝 x] g) : Solved n F x g := by
  obtain ⟨C,hC⟩ := hs
  exact ⟨C,hC.congr (C.lim.eventually h)⟩

theorem Solved.mul_unit {f g : E → ℂ} (hs : Solved n F x f) (hg : AnalyticAt ℂ g x) (hn : g x ≠ 0) :
    Solved n F x (fun p => f p * g p) := by
  obtain ⟨C,hC⟩ := hs
  exact ⟨C,hC.mul (Normal.unit (hg.comp_of_eq C.analytic C.center) (by simpa [C.center] using hn))⟩

def Resolves (n : ℕ) : Prop :=
  ∀ (F : Ultrafilter (Vec n)), (F : Filter (Vec n)) ≤ 𝓝 0 →
    ∀ (f : Vec n → ℂ), AnalyticAt ℂ f 0 → (∃ᶠ y in 𝓝 0, f y ≠ 0) → Solved n F 0 f

end
end ZilberPink.ComplexGerms.Resolution
