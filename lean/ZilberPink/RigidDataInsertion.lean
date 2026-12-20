import ZilberPink.RigidDataExpansion
import ZilberPink.RigidDataRestriction

/-!
# Projected isolation after inserting an apparent pole
-/

namespace ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered

open Function Set Filter Coordinates PlaneVariation LogDegree Matrix
open PathCover PlaneFlag FrameTuple FreeCoordinates BoundaryFamily RealizedFamily GaugeFamily ArithmeticKernel
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r h l : ℕ} {d : Fin r → ℤ} {W : Slots d l → Ring h}
    {v : Vec h → Fin l → ℂ} {y : Vec (h+r*r)} {P : Finset ℂ} {x : ℂ}

namespace RigidData

def markedExpand (W : Slots d l → Ring h) (π : Fin l → Fin h) (F : Ring h)
    (y : Vec (h+r*r)) : Vec (width d l h+r*r) :=
  pack (expand W π F (base h r y)) (FrameTuple.matrix h r y)

def contract (d : Fin r → ℤ) (l h : ℕ) (u : Vec (width d l h+r*r)) : Vec (h+r*r) :=
  pack (base _ _ u ∘ recoverSlot d l h) (FrameTuple.matrix _ _ u)

theorem contract_expand (W : Slots d l → Ring h) (π : Fin l → Fin h) (F : Ring h)
    (y : Vec (h+r*r)) : contract d l h (markedExpand W π F y) = y := by
  simp only [contract,markedExpand,base_pack,matrix_pack,recover_expand,pack_base_matrix]

theorem continuous_contract (d : Fin r → ℤ) (l h : ℕ) : Continuous (contract d l h) := by
  apply continuous_pi
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [contract,pack,Fin.append_left,Function.comp_apply,base]
    exact continuous_apply _
  simp only [contract,pack,Fin.append_right,FrameTuple.matrix]
  exact continuous_apply _

theorem isolated_insertion (π : Fin l → Fin h) (F : Ring h)
    (hi : IsolatedData W (fun s => s ∘ π) x y) (hm : (FrameTuple.matrix h r y).det ≠ 0)
    (hf : ∀ t, Specialization.Specializes (base h r y) t →
      punctures (fun s => s ∘ π) t = P ∧ scalarPart (basis W t) = polePolynomial P)
    {R : ℝ} (hR : ∀ u : ℂ, R < ‖u‖ → ∀ (A B : ℂ → Mat r) (M : Mat r), M.det ≠ 0 →
      AnalyticOnNhd ℂ A (punctured P) → (∀ t ∉ insert u P, A t = B t) →
      IntegralSystem (insert u P) B x M → IntegralSystem P A x M)
    (hF : R < ‖Specialization.value (base h r y) F‖) :
    IsolatedData (primary d (l+1) 0 h) (polesOf d (l+1) 0 h) x (markedExpand W π F y) := by
  let e := markedExpand W π F y
  let f := contract d l h
  have hj : base _ _ e = expand W π F (base h r y) := base_pack _ _
  constructor
  · simp only [IntegralAt,markedExpand,base_pack,matrix_pack,punctures_expand]
    exact restrict_integral hi.1 (Finset.subset_insert ..) (fun z hz =>
      coeff_expand W π F _ (fun hh => hz (Finset.mem_insert.mpr (.inl hh))))
  have ht : Tendsto f (𝓝 e) (𝓝 y) := by
    have hh := (continuous_contract d l h).tendsto (markedExpand W π F y)
    rwa [contract_expand] at hh
  have hM : ∀ᶠ w in 𝓝 y, (FrameTuple.matrix h r w).det ≠ 0 :=
    (continuous_mark h r).matrix_det.continuousAt.eventually_ne hm
  have hL : ∀ᶠ w in 𝓝 y, R < ‖Specialization.value (base h r w) F‖ :=
    ((Specialization.continuous_value F).norm.continuousAt.comp
      (analytic_base h r y).continuousAt).eventually (lt_mem_nhds hF)
  filter_upwards [ht.eventually hi.2,ht.eventually hM,ht.eventually hL] with u hu hm hk hsp hI
  let t := base h r (f u)
  have ht' : t = base _ _ u ∘ recoverSlot d l h := base_pack _ _
  rw [hj] at hsp
  obtain ⟨hv,he⟩ := specializes_expand W π F _ hsp
  rw [← ht'] at hv he
  obtain ⟨hp,hd⟩ := hf _ hv
  have hA : AnalyticOnNhd ℂ (coeff W t) (punctured P) := fun _ hz =>
    (analytic_system hd hz).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hl : IntegralAt W (fun s => s ∘ π) x (f u) := by
    unfold IntegralAt at hI ⊢
    rw [he,punctures_expand,hp] at hI
    change IntegralSystem (punctures _ t) (coeff W t) x _
    rw [hp]
    have hmat : FrameTuple.matrix h r (f u) = FrameTuple.matrix _ _ u := matrix_pack _ _
    rw [← hmat] at hI
    exact hR _ hk _ _ _ hm hA (fun z hz =>
      coeff_expand W π F t (fun hh => hz (Finset.mem_insert.mpr (.inl hh)))) hI
  exact he.trans ((congrArg (expand W π F) (hu hv hl)).trans hj.symm)

end RigidData

end
end ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered
