import ZilberPink.RigidDataInsertion
import ZilberPink.RigidDataDeleted

/-!
# Encoding an isolated coefficient by deleting an ordinary point
-/

namespace ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered

open Function Set Filter Coordinates PlaneVariation LogDegree Matrix
open PathCover PlaneFlag FrameTuple FreeCoordinates BoundaryFamily RealizedFamily GaugeFamily ArithmeticKernel
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r h l : ℕ} {d : Fin r → ℤ} {W : Slots d l → Ring h}
    {v : Vec h → Fin l → ℂ} {y : Vec (h+r*r)} {P : Finset ℂ} {x : ℂ}

namespace RigidData

private theorem fixed_data (π : Fin l → Fin h) {s t : Vec h}
    (hp : ∀ p ∈ P, IsAlgebraic ℚ p) (he : punctures (fun s => s ∘ π) s = P)
    (hd : scalarPart (basis W s) = polePolynomial P) (ht : Specialization.Specializes s t) :
    punctures (fun s => s ∘ π) t = P ∧ scalarPart (basis W t) = polePolynomial P := by
  have hv : t ∘ π = s ∘ π := by
    funext i
    have hz : s (π i) ∈ P := he ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    exact specializes_fixed_entry ht _ (hp _ hz)
  have h₀ : (scalarPart W).map (Specialization.value s) = polePolynomial P := (scalar_basis W s).trans hd
  refine ⟨?_,(scalar_basis W t).symm.trans ((fixed_poly ht (scalarPart W) ?_).trans h₀)⟩
  · unfold punctures at he ⊢
    change Finset.univ.image (t ∘ π) = P
    rwa [hv]
  rw [h₀]
  exact algebraic_polePolynomial hp

private theorem far_translate (z : ℂ) (B : ℝ) : ∃ n : ℕ, B < ‖z+(n:ℂ)‖ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (B+‖z‖)
  refine ⟨n,?_⟩
  have hz := norm_sub_le (z+(n:ℂ)) z
  rw [add_sub_cancel_left,Complex.norm_natCast] at hz
  linarith

/-- The additional puncture is ordinary for the initial equation. We
translate it past the finitely many generator loops and leave the
ordinary marking unchanged. -/
theorem exists_puncture (π : Fin l → Fin h)
    (hi : IsolatedPolarized W (fun s => s ∘ π) x y)
    (he : punctures (fun s => s ∘ π) (base h r y) = P)
    (hp : ∀ p ∈ P, IsAlgebraic ℚ p) (hx : IsAlgebraic ℚ x) (G : Ring h) :
    ∃ n : ℕ, let u := Specialization.value (base h r y) G + (n:ℂ)
      u ∉ insert x P ∧ insert u P ∈ isolatedConfigurations := by
  unfold IsolatedPolarized at hi
  dsimp only at hi
  rw [he] at hi
  obtain ⟨hi,hn,⟨T,w,a,Q,hpol⟩,hd⟩ := hi
  have hz := hpol
  obtain ⟨hx',V,L,_,_,_,hM,_⟩ := hz
  have hm : (FrameTuple.matrix h r y).det ≠ 0 := hM ▸ L.det _
  let s := base h r y
  obtain ⟨R,hR⟩ := exists_integral_radius (r:=r) (⟨x,hx'⟩ : punctured P)
  obtain ⟨B,hB⟩ := ((insert x P).finite_toSet.image norm).bddAbove
  obtain ⟨n,hn'⟩ := far_translate (Specialization.value s G) (max R B)
  let F := G + (n : Ring h)
  let u := Specialization.value s F
  have hu : u = Specialization.value s G + (n:ℂ) := by simp only [u,F,map_add,map_natCast]
  rw [← hu] at hn'
  have hu' : u ∉ insert x P := fun hh => (hB ⟨u,hh,rfl⟩).not_gt ((le_max_right _ _).trans_lt hn')
  have hP : u ∉ P := fun hh => hu' (Finset.mem_insert_of_mem hh)
  have hₓ : x ∉ insert u P := by
    rw [Finset.mem_insert,not_or]
    exact ⟨fun h => hu' (Finset.mem_insert.mpr (.inl h.symm)),hx'⟩
  refine ⟨n,?_⟩
  rw [← hu]
  let j := markedExpand W π F y
  have hh := isolated_insertion π F hi hm (fun _ ht => fixed_data π hp he hd ht) hR
    ((le_max_left _ _).trans_lt hn')
  have hD : punctures (polesOf d (l+1) 0 h) (base _ _ j) = insert u P := by
    simp only [j,markedExpand,base_pack,punctures_expand,he,u,s]
  have hEq : ∀ t ∉ insert u P, coeff W s t = coeff (primary d (l+1) 0 h) (base _ _ j) t := by
    intro t ht
    rw [show base _ _ j = expand W π F s from base_pack _ _]
    exact coeff_expand W π F s (fun h => ht (Finset.mem_insert.mpr (.inl h)))
  have hA : AnalyticAt ℂ (coeff W s) u :=
    (analytic_system hd hP).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have ht : IsolatedPolarized (primary d (l+1) 0 h) (polesOf d (l+1) 0 h) x j := by
    unfold IsolatedPolarized
    dsimp only
    rw [hD]
    refine ⟨hh,insert_normal hn hP hA hEq,⟨T,w,a,Q,?_⟩,?_⟩
    · rw [show FrameTuple.matrix _ _ j = FrameTuple.matrix h r y from matrix_pack _ _]
      exact restrict_polarized hpol (Finset.subset_insert ..) hₓ hEq
    rw [show base _ _ j = expand W π F s from base_pack _ _,basis_expand]
    exact denominator_factor _ _ hP hd
  refine ⟨hu',?_⟩
  simp only [isolatedConfigurations,isolatedPunctures,mem_iUnion,mem_image]
  exact ⟨r,d,l+1,0,h,⟨x,mem_algebraicClosure_iff.mpr hx⟩,j,ht,hD⟩

end RigidData

end
end ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered
