import ZilberPink.AnalyticDomainClosure

/-!
# Continuation of complex flag-preserving operators

A parametrization covering a neighborhood with a
holomorphic flag frame suffices. No splitting, weight
or rationality of the operator is used.
-/

namespace ZilberPink.PairedFlags

open Coordinates ComplexGerms Filter Set
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {r : ℕ} (a : Fin r → ℤ) (H : X → Mat r)

def FlagAnalyticAt (x : X) : Prop :=
  ∃ (d : ℕ) (g : Vec d → X) (B : Vec d → Mat r), g 0 = x ∧ 𝓝 x ≤ map g (𝓝 0) ∧
    (∀ᶠ t in 𝓝 0, ContinuousAt g t) ∧ (∀ i j, AnalyticAt ℂ (fun t => B t i j) 0) ∧
    ∀ᶠ t in 𝓝 0, (B t).det ≠ 0 ∧ ∀ p, step a (B t) p = step a (H (g t)) p

def FlagGerm (D : Mat r) (x : X) : Prop :=
  ∀ᶠ y in 𝓝 x, D ∈ parabolic a (H y)

variable {a H}

theorem FlagGerm.self {D : Mat r} {x : X} (h : FlagGerm a H D x) : D ∈ parabolic a (H x) :=
  (show ∀ᶠ y in 𝓝 x, D ∈ parabolic a (H y) from h).self_of_nhds

omit [TopologicalSpace X] in
private theorem zeros_flag {d : ℕ} {g : Vec d → X} {B : Vec d → Mat r}
    (ha : ∀ i j, AnalyticAt ℂ (fun t => B t i j) 0)
    (he : ∀ᶠ t in 𝓝 0, (B t).det ≠ 0 ∧ ∀ p, step a (B t) p = step a (H (g t)) p)
    (D : Mat r) : ZerosAt {t | D ∈ parabolic a (H (g t))} 0 := by
  classical
  let q := fun (ij : lowerEntries a) (t : Vec d) => lowerCoordinates a (B t) D ij
  refine ⟨Finset.univ.image q, ?_, ?_⟩
  · rintro _ hf
    obtain ⟨ij,_,rfl⟩ := Finset.mem_image.mp hf
    exact analytic_mul_frame (analytic_mul_frame (analytic_inverse_frame ha he.self_of_nhds.1)
      (B := fun _ => D) (fun _ _ => analyticAt_const)) ha ij.val.1 ij.val.2
  filter_upwards [he] with t ht
  simp only [Finset.forall_mem_image, Finset.mem_univ, true_implies]
  change D ∈ parabolicSpace a (H (g t)) ↔ ∀ ij, lowerCoordinates a (B t) D ij = 0
  rw [← parabolicSpace_eq_of_step_eq ht.2]
  change D ∈ parabolic a (B t) ↔ _
  rw [← lowerCoordinates_eq_zero_iff a _ _ (isUnit_iff_ne_zero.mpr ht.1)]
  exact funext_iff

theorem FlagAnalyticAt.germ_of_frequently {x : X} (h : FlagAnalyticAt a H x)
    {D : Mat r} (hf : ∃ᶠ y in 𝓝 x, FlagGerm a H D y) : FlagGerm a H D x := by
  obtain ⟨d,g,B,_,ho,hc,ha,he⟩ := h
  let S := {t | D ∈ parabolic a (H (g t))}
  have hh : ∃ᶠ t in 𝓝 0, FlagGerm a H D (g t) := hf.filter_mono ho
  have ht : (0 : Vec d) ∈ closure (interior S) := by
    apply mem_closure_iff_frequently.mpr
    exact (hh.and_eventually hc).mono fun t h' =>
      mem_interior_iff_mem_nhds.mpr (h'.2.tendsto.eventually h'.1)
  have hn := (zeros_flag ha he D).mem_interior_of_closure_interior ht
  exact ho (mem_interior_iff_mem_nhds.mp hn)

theorem FlagAnalyticAt.near_iff {x : X} (h : FlagAnalyticAt a H x) (D : Mat r) :
    ∀ᶠ y in 𝓝 x, FlagGerm a H D y ↔ FlagGerm a H D x := by
  by_cases hx : FlagGerm a H D x
  · exact (eventually_eventually_nhds.mpr hx).mono fun _ hy => iff_of_true hy hx
  exact (not_frequently.mp (mt h.germ_of_frequently hx)).mono fun _ hy => iff_of_false hy hx

theorem FlagGerm.continue [PreconnectedSpace X] (ha : ∀ x, FlagAnalyticAt a H x)
    {D : Mat r} {x : X} (h : FlagGerm a H D x) (y : X) : D ∈ parabolic a (H y) := by
  have hc : IsLocallyConstant (FlagGerm a H D) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun t => ((ha t).near_iff D).mono fun _ ht => propext ht
  exact ((hc.apply_eq_of_preconnectedSpace x y) ▸ h).self

end ZilberPink.PairedFlags
