import ZilberPink.MixedImageAnalytic
import ZilberPink.BoundaryAlgebraicity

/-!
# Zariski closedness from holomorphic charts covering approaches in the affine cone
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

namespace ProjectiveModel
variable {A : Set X}

theorem rep_mem_closure_coneOf (hA : ∀ x ∉ A, M.Near x (fun y => y ∉ A)) (x : X) :
    M.rep x ∈ closure (M.coneOf A) ↔ x ∈ A := by
  refine ⟨fun hx => ?_,fun h => subset_closure ((M.rep_mem_coneOf _ _).mpr h)⟩
  by_contra hn
  have hh := (hA x hn).lift_rep (one_ne_zero : (1:ℂ) ≠ 0)
  rw [one_smul] at hh
  obtain ⟨v,hv,he,h'⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually
    ((eventually_ne_nhds (M.nonzero x)).and hh)).exists
  obtain ⟨y,hy,a,ha,rfl⟩ := hv.resolve_left he
  exact h' y a ha rfl hy

theorem isClosed_of_analyticReach (hA : ∀ x ∉ A, M.Near x (fun y => y ∉ A))
    (ha : ∀ u : Vec n, u ≠ 0 → AnalyticReach (M.coneOf A) u) : IsClosed A := by
  have h : AnalyticCone (closure (M.coneOf A)) := by
    refine ⟨subset_closure (.inl rfl),fun v hv c => ?_,fun u hu => (ha u hu).zerosAt⟩
    have hc : Continuous (fun w : Vec n => c • w) := by fun_prop
    refine isClosed_closure.mem_of_frequently_of_tendsto ?_ (hc.tendsto v)
    refine (mem_closure_iff_frequently.mp hv).mono fun w hw => subset_closure ?_
    by_cases h' : c = 0
    · exact Or.inl (by simp [h'])
    rcases hw with rfl|⟨x,hx,d,hd,rfl⟩
    · exact Or.inl (smul_zero _)
    exact Or.inr ⟨x,hx,c*d,mul_ne_zero h' hd,smul_smul _ _ _⟩
  exact (M.closed_iff _).mpr ⟨_,h.algebraic,Set.ext fun x => (rep_mem_closure_coneOf hA x).symm⟩

end ProjectiveModel
end
end ZilberPink.Coordinates
