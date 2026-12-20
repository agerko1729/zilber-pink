import ZilberPink.AffinePowerCoordinates
import ZilberPink.TupleSpecialization
import ZilberPink.QuadraticSlicePoles

/-! Choosing algebraic endpoints away from a closed exceptional set on a principal open. -/

namespace ZilberPink.Coordinates.AffinePrincipal

open Set Function Filter Module
open scoped Topology
noncomputable section

variable {d n : ℕ} {p : PrimeChart.Pol d}

theorem exists_algebraic_off (hp : p ≠ 0) {U : Set (Vec d)} (ho : IsOpen U) (hne : U.Nonempty)
    {D : Set (obj p hp).X} (hD : IsClosed D) (hn : D ≠ univ) :
    ∃ t : region p, t.val ∈ U ∧ into p t ∉ D ∧ ∀ i, IsAlgebraic ℚ (t.val i) := by
  let B := obj p hp
  obtain ⟨v,hv⟩ := hne
  obtain ⟨x,hx,hxU⟩ := ((PrimeChart.frequently_eval_ne hp v).and_eventually (ho.eventually_mem hv)).exists
  let y : region p := ⟨x,hx⟩
  have hy : points p y ∈ closure (B.M.value ⁻¹' ((whole B.X : Set B.X) \ D)) := by
    rw [B.M.closure_diff hD (fun h => hn (eq_univ_of_univ_subset h))]
    trivial
  have hz : ∀ᶠ z in 𝓝 (points p y), ((points p).symm z).val ∈ U := by
    have ha : ((points p).symm (points p y)).val ∈ U := by rwa [Homeomorph.symm_apply_apply]
    exact (continuous_subtype_val.comp (points p).symm.continuous).continuousAt.eventually (ho.eventually_mem ha)
  obtain ⟨z,⟨_,hzD⟩,hzU⟩ := ((mem_closure_iff_frequently.mp hy).and_eventually hz).exists
  let T : Set (region p) := {t | t.val ∈ U ∧ into p t ∉ D}
  have ht : IsOpen T := (ho.preimage continuous_subtype_val).inter
    (hD.isOpen_compl.preimage ((model p).continuous_value.comp (points p).continuous))
  have ht' : (points p).symm z ∈ T := ⟨hzU,by
    change into p (back p (B.M.value z)) ∉ D
    rwa [into_back]⟩
  have hr : IsOpen (region p) := isOpen_ne_fun p.continuous_eval continuous_const
  have hg := (hr.isOpenMap_subtype_val T ht).mem_nhds (mem_image_of_mem _ ht')
  obtain ⟨_,⟨t,ht,rfl⟩,ha,_⟩ := mem_closure_iff_nhds.mp (Specialization.algebraic_dense _) _ hg
  exact ⟨t,ht.1,ht.2,ha⟩

theorem exists_algebraic_transverse (hp : p ≠ 0) {n : ℕ} (hn : n < d)
    (x : Vec d) (A : Vec n →L[ℂ] Vec d) :
    ∃ t : region p, (∀ i, IsAlgebraic ℚ (t.val i)) ∧ x-t.val ∉ A.toLinearMap.range := by
  let H := A.toLinearMap.range
  have hh : H ≠ ⊤ := by
    intro h
    have he := LinearMap.finrank_range_le A.toLinearMap
    change finrank ℂ H ≤ _ at he
    rw [h,finrank_top,finrank_pi,finrank_pi,Fintype.card_fin,Fintype.card_fin] at he
    omega
  obtain ⟨v,hv⟩ : ∃ v, v ∉ H := by
    by_contra! h
    exact hh (top_unique fun v _ => h v)
  let U := {u : Vec d | x-u ∉ H}
  have hU : IsOpen U := H.closed_of_finiteDimensional.isOpen_compl.preimage (continuous_const.sub continuous_id)
  have hne : U.Nonempty := ⟨x-v,by simpa [U] using hv⟩
  obtain ⟨t,ht,_,ha⟩ := exists_algebraic_off hp hU hne isClosed_empty empty_ne_univ
  exact ⟨t,ha,ht⟩

end
end ZilberPink.Coordinates.AffinePrincipal
