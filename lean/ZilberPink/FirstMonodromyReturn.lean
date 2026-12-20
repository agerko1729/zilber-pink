import ZilberPink.FirstMonodromyBranches
import ZilberPink.FirstMonodromyCriterion

/-! The matrix of continuation around a loop, in the given initial frame. -/

namespace ZilberPink.Fuchsian.Infinitesimal

open DiskFlow Coordinates Filter Set Matrix
open scoped Topology Matrix.Norms.Frobenius unitInterval
noncomputable section

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
variable {r : ℕ} {D : Set ℂ} {x : D} {A : ℂ → Mat r} {γ : Path x x} {N : Mat r}

/-- Outside the domain of continuation the value is immaterial. -/
def returnMatrix (A : ℂ → Mat r) (γ : Path x x) (N : Mat r) : Mat r := by
  classical
  exact if h : ∃ f, Along (LinearAt A) γ f ∧ f 0 = N then N⁻¹ * h.choose 1 else 0

theorem returnMatrix_eq {f : I → Mat r} (ha : ∀ s, AnalyticAt ℂ A (γ s).val)
    (h : Along (LinearAt A) γ f) (h₀ : f 0 = N) : returnMatrix A γ N = N⁻¹ * f 1 := by
  classical
  have he : ∃ g, Along (LinearAt A) γ g ∧ g 0 = N := ⟨f,h,h₀⟩
  let g := fun s => (γ s).val
  let R := Set.range g
  let δ : Path (⟨g 0,mem_range_self 0⟩ : R) (⟨g 1,mem_range_self 1⟩ : R) :=
    ⟨⟨fun s => ⟨g s,mem_range_self s⟩,(continuous_subtype_val.comp γ.continuous).subtype_mk _⟩,rfl,rfl⟩
  have hR : AnalyticOnNhd ℂ A R := fun _ ⟨s,hs⟩ => hs ▸ ha s
  have hu := (linearTable hR).eq_of_same (γ:=δ) (f:=he.choose) (g:=f) he.choose_spec.1 h
    (he.choose_spec.2.trans h₀.symm)
  rw [returnMatrix,dif_pos he,hu]

theorem returnMatrix_eq_transport (ha : AnalyticOnNhd ℂ A D) (γ : Path x x) (N : Mat r) :
    returnMatrix A γ N = N⁻¹ * (linearTable ha).transport.move γ N := by
  obtain ⟨f,h,h₀,h₁⟩ := (linearTable ha).transport.continuation γ N
  rw [returnMatrix_eq (fun s => ha _ (γ s).property) h h₀,h₁]

theorem returnMatrix_homotopic (ha : AnalyticOnNhd ℂ A D) {δ : Path x x} (h : γ.Homotopic δ)
    (N : Mat r) : returnMatrix A γ N = returnMatrix A δ N := by
  rw [returnMatrix_eq_transport ha,returnMatrix_eq_transport ha,(linearTable ha).transport.homotopic h]

def framedReturn (A : Z × ℂ → Mat r) (γ : Path x x) (L : Z → Mat r) (w : Z) :=
  returnMatrix (fun t => A (w,t)) γ (L w)

theorem Branches.framedReturn_eq {B : Z × ℂ → Mat r} {a : Z} {W : I → Z → Mat r}
    (h : Branches B a γ W) (ha : ∀ s, AnalyticAt ℂ B (a,(γ s).val)) :
    framedReturn B γ (W 0) =ᶠ[𝓝 a] fun w => (W 0 w)⁻¹ * W 1 w := by
  let g := fun s => (γ s).val
  have hh : ∀ᶠ w in 𝓝 a, ∀ z ∈ Set.range g, AnalyticAt ℂ B (w,z) := by
    apply (isCompact_range (continuous_subtype_val.comp γ.continuous)).eventually_forall_of_forall_eventually
    rintro _ ⟨s,rfl⟩
    exact (ha s).eventually_analyticAt
  filter_upwards [h,hh] with w hw he
  have hk (s : I) : AnalyticAt ℂ (fun z => B (w,z)) (γ s).val :=
    (he _ (mem_range_self s)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  exact returnMatrix_eq hk hw rfl

end
end ZilberPink.Fuchsian.Infinitesimal
