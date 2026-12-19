import ZilberPink.PointSheetHeight
import ZilberPink.LowDomainOptima

/-!
# Restricting point estimates to orbit drops of at least two

Every optimal arithmetic member except an input component
lies wholly in the exceptional point set. The components
have a common intrinsic height bound by finiteness.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set Precision
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r}

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {A : Set X} {Z : ℕ → Subvariety X}

theorem HasPointHeightWitnesses.of_orbit_drop (hM : M.StableOverAlgebraics)
    (hA : Chow.DefinedOverAlgebraics M.chow A)
    (h : V.HasPointHeightWitnesses (A ∩ {x | V.pointOrbitRank x + 2 ≤ V.data.a (whole X)})) :
    V.HasPointHeightWitnesses A := by
  letI := M.noetherian
  obtain ⟨x,_⟩ := (whole X).isIrreducible.nonempty
  have hc := M.isClosed_of_described (Chow.described_of_definedOverAlgebraics (M.coordinates_pos x) hA)
  obtain ⟨N,hN⟩ := ((finite_maximalMembers_inside hc).image V.intrinsicHeight).bddAbove
  obtain ⟨H,hH,h⟩ := h
  refine ⟨fun k => max N (H k),(subpower_const tendsto_id N).max hH,?_⟩
  filter_upwards [h] with k h Y hY hk y hy hy'
  have hi := sdim_strictMono (M.height_lt_top (whole X))
  obtain ⟨C,hC,hYC⟩ := exists_maximal_above sdim (inside A) (sdim (whole X))
    (fun Y _ => hi.monotone (le_whole Y)) (fun _ _ _ _ hp => hi hp) hY.1.1
  rcases hYC.eq_or_lt with rfl | hlt
  · exact ⟨Y,hy,le_rfl,(hN (mem_image_of_mem _ hC)).trans
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (le_max_left ..)))⟩
  have hd := hi hlt
  have he := hY.2 C ⟨hC.1,hM.component_defined hc hA hC⟩ hlt
  change V.data.a Y - sdim Y < V.data.a C - sdim C at he
  have ht := V.domain_mono (le_whole C)
  have hr (x) (hx : x ∈ (Y : Set X)) : V.pointOrbitRank x + 2 ≤ V.data.a (whole X) := by
    have hm := (V.domain_isGreatest Y).2 ⟨x,hx,rfl⟩
    omega
  have ho : Y ∈ optima V.data.e (M.arithmeticInside (A ∩ {x | V.pointOrbitRank x + 2 ≤ V.data.a (whole X)})) :=
    ⟨⟨fun x hx => ⟨hY.1.1 hx,hr x hx⟩,hY.1.2⟩,fun W hW => hY.2 W ⟨hW.1.trans inter_subset_left,hW.2⟩⟩
  obtain ⟨W,hw,hd,hh⟩ := h _ ho hk _ hy hy'
  exact ⟨W,hw,hd,hh.trans (Nat.pow_le_pow_right (by decide) (le_max_right ..))⟩

theorem pointHeightWitnesses_of_exceptional (hM : M.StableOverAlgebraics)
    (hA : Chow.DefinedOverAlgebraics M.chow A)
    (h : V.ArithmeticPointHeightBound {x | V.pointOrbitRank x + 2 ≤ V.data.a (whole X)}) :
    V.HasPointHeightWitnesses A := by
  apply HasPointHeightWitnesses.of_orbit_drop hM hA
  apply ArithmeticPointHeightBound.pointHeightWitnesses _ hM
  obtain ⟨N,hN⟩ := h
  exact ⟨N,fun x hx => hN x hx.2⟩

end
end ZilberPink.Coordinates.Variation
