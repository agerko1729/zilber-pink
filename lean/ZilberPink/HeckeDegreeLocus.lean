import ZilberPink.HeckeDegreeMoving

/-!
# Specializing a common determinant

The positive-determinant correspondence is closed in the classical topology.
Generic arithmetic conjugates are classically dense on the component. A
determinant valid generically therefore remains available at specializations.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter Topology
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}

theorem StableOverAlgebraics.dense_generic_orbit (hM : M.StableOverAlgebraics)
    (Y : Subvariety X) {x : X} (hx : x ∈ (Y : Set X)) (he : (Y : Set X) ⊆ M.arithmeticClosure {x}) :
    Dense {y : M.value ⁻¹' (Y : Set X) | ∃ σ, hM.act σ x = M.value y.val} := by
  let A := M.value ⁻¹' (Y : Set X)
  let S := M.arithmeticExceptional (Y : Set X)
  haveI := M.locallyCompactSpace_points
  haveI : LocallyCompactSpace A := (Y.isClosed.preimage M.continuous_value).locallyCompactSpace
  haveI : Countable S := (M.arithmeticExceptional_countable _).to_subtype
  let V := fun D : S => (M.value ∘ (Subtype.val : A → M.Points)) ⁻¹' D.valᶜ
  have ho (D : S) : IsOpen (V D) := (M.isClosed_of_described D.property.1).isOpen_compl.preimage
    (M.continuous_value.comp continuous_subtype_val)
  have hd (D : S) : Dense (V D) := by
    intro t
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    have hv : Subtype.val '' V D = M.value ⁻¹' ((Y : Set X) \ D.val) := by
      ext w
      exact ⟨fun ⟨s,hs,h⟩ => h ▸ ⟨s.property,hs⟩,fun hw => ⟨⟨w,hw.1⟩,hw.2,rfl⟩⟩
    rw [hv,M.closure_diff (M.isClosed_of_described D.property.1) D.property.2]
    exact t.property
  apply (dense_iInter_of_isOpen ho hd).mono
  intro y hy
  apply hM.exists_act_of_closure_eq
  have ht := M.arithmeticClosure_singleton_eq (show M.value y.val ∈ (Y : Set X) from y.property) (by
    rintro ⟨D,hD,h⟩
    exact mem_iInter.mp hy ⟨D,hD⟩ h)
  rw [ht]
  exact Subset.antisymm (M.arithmeticClosure_mono (singleton_subset_iff.mpr hx))
    (M.arithmeticClosure_minimal (hM.arithmeticClosure_defined _) he)

end ZilberPink.Coordinates.ProjectiveModel

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates Set AffineLine Factors
noncomputable section

variable {X I : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {f : I → X → Space twice}

open Filter CM Delta
open scoped Topology

private theorem exists_sheet {n : ℕ} (hn : 0 < n) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    Correspondence n (J z+768) (J w+768) ↔ ∃ A : Rep n, J (frac A.mat z) = J w := by
  constructor
  · intro h
    obtain ⟨A,hd,he⟩ := (correspondence_iff_frac hn hz hw).mp h
    obtain ⟨B,g,hg⟩ := Rep.exists_of_det hn A hd
    exact ⟨B,by rw [← modular_J.frac_mul g (B.det_pos hn) hz,← hg,he]⟩
  rintro ⟨A,h⟩
  exact ⟨z,hz,rfl,A.mat,A.det,by rw [h]⟩

theorem isClosed_correspondence {g k : X → ℂ} (hg : Continuous g) (hk : Continuous k)
    (hu : ∀ x, g x ∉ twice) (hv : ∀ x, k x ∉ twice) {d : ℕ} (hd : 0 < d) :
    IsClosed {x | Correspondence d (jInvariant (g x)) (jInvariant (k x))} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  let u := Patch.pick (g x)
  let v := Patch.pick (k x)
  have ha := PlaneGraph.mem_pick (hu x)
  have hb := PlaneGraph.mem_pick (hv x)
  have he (z : X) (ha : g z ∈ u.region) (hb : k z ∈ v.region) :
      Correspondence d (jInvariant (g z)) (jInvariant (k z)) ↔
        ∃ A : Rep d, J (frac A.mat (u.value (g z))) = J (v.value (k z)) := by
    rw [← J_patch _ ha,← J_patch _ hb,exists_sheet hd (u.positive_value ha) (v.positive_value hb)]
  have hh (A : Rep d) : ∀ᶠ z in 𝓝 x, J (frac A.mat (u.value (g z))) ≠ J (v.value (k z)) := by
    have h₁ := ((modular_J.analytic _ (frac_pos (A.det_pos hd) (u.positive_value ha))).comp
      (analytic_frac (A.det_pos hd) (u.positive_value ha))).comp (u.analytic_value ha)
    have h₂ := (modular_J.analytic _ (v.positive_value hb)).comp (v.analytic_value hb)
    have hn : J (frac A.mat (u.value (g x))) ≠ J (v.value (k x)) := fun h => hx ((he x ha hb).mpr ⟨A,h⟩)
    exact ((h₁.continuousAt.comp hg.continuousAt).sub (h₂.continuousAt.comp hk.continuousAt)).eventually_ne
      (sub_ne_zero.mpr hn) |>.mono fun _ hz => sub_ne_zero.mp hz
  filter_upwards [hg.continuousAt.preimage_mem_nhds (u.isOpen.mem_nhds ha),
    hk.continuousAt.preimage_mem_nhds (v.isOpen.mem_nhds hb),eventually_all.mpr hh] with z ha hb hh he'
  obtain ⟨A,h⟩ := (he z ha hb).mp he'
  exact hh A h

namespace ArithmeticParameters

variable [IrreducibleSpace X] {hM : M.StableOverAlgebraics} (h : ArithmeticParameters hM f)
include h

omit [IrreducibleSpace X] in
private theorem coord_continuous (i : I) : Continuous (fun x : M.Points => values f (M.value x) i) := by
  change Continuous ((Subtype.val ∘ (classicalLine twice).symm) ∘ (h.regular i).onPoints)
  exact (continuous_subtype_val.comp (classicalLine twice).symm.continuous).comp (h.regular i).onPoints.continuous

theorem specializes {Y : Subvariety X} {x : X} (hx : x ∈ (Y : Set X)) (he : (Y : Set X) ⊆ M.arithmeticClosure {x})
    {i j : I} {d : ℕ} (hd : 0 < d) (hm : Correspondence d (jInvariant (values f x i)) (jInvariant (values f x j))) :
    ∀ y ∈ (Y : Set X), Correspondence d (jInvariant (values f y i)) (jInvariant (values f y j)) := by
  let A := M.value ⁻¹' (Y : Set X)
  let v := fun i (t : A) => values f (M.value t.val) i
  have hv (i : I) : Continuous (v i) := (h.coord_continuous i).comp continuous_subtype_val
  have hn (i : I) (t : A) : v i t ∉ twice := coord_notMem (f i (M.value t.val))
  have hc := isClosed_correspondence (hv i) (hv j) (hn i) (hn j) hd
  have ha : {t : A | ∃ σ, hM.act σ x = M.value t.val} ⊆
      {t | Correspondence d (jInvariant (v i t)) (jInvariant (v j t))} := by
    rintro t ⟨σ,hσ⟩
    change Correspondence d (jInvariant (values f (M.value t.val) i)) (jInvariant (values f (M.value t.val) j))
    rw [← hσ,h.equivariant,h.equivariant]
    simpa only [map_jInvariant] using hm.map hd σ.toRingEquiv
  intro y hy
  let t : A := ⟨M.point y,hy⟩
  change Correspondence d (jInvariant (v i t)) (jInvariant (v j t))
  exact closure_minimal ha hc (hM.dense_generic_orbit Y hx he t)

theorem moving_match_bound [Finite I] :
    ∃ N : ℕ, ∀ {Y : Subvariety X}, Chow.DefinedOverAlgebraics M.chow (Y : Set X) →
      ∀ {i j}, ¬ (Frozen f Y i ∧ Frozen f Y j) →
      (∀ x ∈ (Y : Set X), PeriodMatch (values f x i) (values f x j)) →
      ∃ d, 0 < d ∧ d ≤ (2+M.chartCost Y)^N ∧
        ∀ y ∈ (Y : Set X), Correspondence d (jInvariant (values f y i)) (jInvariant (values f y j)) := by
  obtain ⟨N,hN⟩ := h.moving_index
  refine ⟨N,fun {Y} hY {i j} hi hm => ?_⟩
  obtain ⟨x,hx,he⟩ := M.exists_arithmetic_generic Y
  obtain ⟨hd,ht⟩ := matchIndex_spec (coord_notMem _) (coord_notMem _) (hm x hx)
  exact ⟨_,hd,hN hY hx he i j hi,h.specializes hx he hd ht⟩

end ArithmeticParameters
end
end ZilberPink.Legendre.IsogenyHeight
