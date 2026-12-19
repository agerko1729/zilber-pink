import ZilberPink.ACKBranches

/-!
# Assembling the arc germs of a curve image

The parameter and its reciprocal range over two
compact unit disks. Adjoining the chosen target
point accounts for the centers of extended arcs.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection

open Set Filter Metric
open scoped Topology

noncomputable section

namespace LinePatches

def coordinate (i : Bool) (t : ℂ) := if i then t⁻¹ else t

private theorem coordinate_inj (i : Bool) : Function.Injective (coordinate i) := by
  cases i
  · exact Function.injective_id
  exact inv_injective

theorem coordinate_generic (P : Finset ℂ) (i : Bool) (t : ℂ) :
    ∀ᶠ z in 𝓝[≠] t, AnalyticAt ℂ (coordinate i) z ∧ coordinate i z ∉ P := by
  have hh := eventually_eq_of_finite
    (((P.finite_toSet).preimage (coordinate_inj i).injOn).insert 0) t
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hn
  have h₀ : z ≠ 0 := fun h => hn (hz (Or.inl h))
  refine ⟨?_,fun h => hn (hz (Or.inr h))⟩
  cases i
  · exact analyticAt_id
  exact analyticAt_id.inv h₀

abbrev Para := Bool × closedBall (0 : ℂ) 1

theorem parameter_surjective (z : ℂ) : ∃ v : Para, coordinate v.1 v.2.val = z := by
  by_cases h : ‖z‖ ≤ 1
  · exact ⟨(false,⟨z,by simpa using h⟩),rfl⟩
  have hi : ‖z⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_not_ge h)
  exact ⟨(true,⟨z⁻¹,by simpa using hi⟩),inv_inv _⟩

end LinePatches

open LinePatches

variable {T : Type} [TopologicalSpace T] {n : ℕ} {N : ProjectiveModel T n}
    {P : Finset ℂ} (G : N.CurveProjection P)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {q : T → E} {U : Set T} {b : E}

include G in
theorem arcs_of_test (ha : ArcTest N q U b) :
    ∃ (ι : Type) (_ : Finite ι) (c : ι → ℂ → E), (∀ i, AnalyticAt ℂ (c i) 0) ∧
      (∀ i, c i 0 = b) ∧ 𝓝[insert b (q '' U)] b = ⨆ i, map (c i) (𝓝 0) := by
  let R := fun x : Para => insert b (q '' {y ∈ U | AffineLine.coord (G.f y) = coordinate x.1 x.2.val})
  have he : (⋃ x, R x) = insert b (q '' U) := by
    ext y
    rw [mem_iUnion]
    constructor
    · rintro ⟨x,h | ⟨t,⟨ht,_⟩,he⟩⟩
      · exact Or.inl h
      exact Or.inr ⟨t,ht,he⟩
    rintro (h|⟨t,ht,he⟩)
    · obtain ⟨x,_⟩ := parameter_surjective 0
      exact ⟨x,Or.inl h⟩
    obtain ⟨x,hx⟩ := parameter_surjective (AffineLine.coord (G.f t))
    exact ⟨x,Or.inr ⟨t,⟨ht,hx.symm⟩,he⟩⟩
  rw [← he]
  apply ComplexGerms.exists_arcs_of_compact
  intro x
  obtain ⟨I,hI,c,hc,h₀,hu,hv⟩ := G.local_arcs (coordinate_generic P x.1 x.2.val) ha
  refine ⟨I,hI,c,hc,h₀,by rw [he]; exact hu,fun W hW => ?_⟩
  have hf : Continuous (fun t : Para × E => (t.1.2.val,t.2)) := by fun_prop
  have hh : ∀ᶠ t in 𝓝 (x,b), t.1.1 = x.1 :=
    ((continuous_fst.comp continuous_fst).tendsto (x,b)).eventually
      (show ∀ᶠ j in 𝓝 x.1, j = x.1 by simp)
  filter_upwards [(hf.tendsto (x,b)).eventually (hv W hW),hh] with t ht he hy
  unfold R at hy
  rw [he] at hy
  exact ht hy

end
end ZilberPink.Coordinates.ProjectiveModel.CurveProjection
