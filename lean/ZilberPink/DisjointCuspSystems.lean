import ZilberPink.DisjointCuspResidual
import ZilberPink.TriangleCuspSystems

/-!
# Elliptic variations over a curve of modular invariants

The source can have positive-dimensional fibers and arbitrary
coefficients. Only the curve of simultaneous invariant values
needs a large arithmetic envelope.
-/

namespace ZilberPink.Legendre.DisjointCusp

open Set Coordinates ModelObj AffineLine Factors TriangleCusp
noncomputable section

variable {S : ModelObj} {k r : ℕ} {V : Variation S.M r}
    (U : Fin k → UpperCharts S.M) {C : Subvariety (target k).X}

theorem finite_modular_input (hr : ∀ x, V.pointOrbitRank x = (classes (fun i => (U i).value x x)).ncard)
    {A : Set S.X} (hA : IsClosed A) (hc : ∀ x ∈ A, jValues U x ∈ (C : Set (target k).X))
    {l : ℤ} (ha : ∀ x ∈ A, V.pointOrbitRank x ≤ l)
    (hopt : ∀ Y : Subvariety (power k).X, (Y : Set (power k).X) ⊆ invariants k ⁻¹' (C : Set (target k).X) →
      (joint k).V.data.a Y ≤ l → (optima (joint k).V.data.e (inside (Y : Set (power k).X))).Finite) :
    (optima V.data.e (inside A)).Finite := by
  let T := S.power line k
  let B := modularLifts U ∩ S.param line k ⁻¹' A
  let g := S.param_regular line k
  let b := Classical.arbitrary origin.X
  let π := T.powerMap origin line (fun _ => b) (S.slot line k)
  have hπ : T.M.RegularInCharts (power k).M π :=
    T.regular_powerMap origin line (T.M.regular_const origin.M b) (S.slot_regular line k)
  have hs (x : T.X) (i : Fin k) : origin.slot line k i (π x) = S.slot line k i x :=
    T.slot_powerMap origin line _ _ _ _
  let W := (joint k).V.pullback hπ
  have hb : IsClosed B := (isClosed_modularLifts U).inter (hA.preimage g.continuous)
  have he : S.param line k '' B = A := by
    refine Subset.antisymm (image_subset_iff.mpr inter_subset_right) ?_
    intro x hx
    obtain ⟨y,hy,rfl⟩ := exists_modularLift U x
    exact ⟨y,⟨hy,hx⟩,rfl⟩
  have hf : ∀ x, (B ∩ S.param line k ⁻¹' {x}).Finite :=
    fun x => (finite_modularLift U x).subset fun _ h => ⟨h.1.1,h.2⟩
  have hJ (y : T.X) (hy : y ∈ B) : (fun i => (U i).jValue (S.param line k y)) = js (origin.slot line k) (π y) := by
    funext i
    rw [js,hs]
    exact hy.1 i
  have hr' (y : T.X) (hy : y ∈ B) : V.pointOrbitRank (S.param line k y) = W.pointOrbitRank y := by
    let x := S.param line k y
    let u := values (origin.slot line k) (π y)
    have hu (i) : u i ∉ twice := coord_notMem _
    have hv (i) : 0 < (periods u i).im := (Patch.pick _).positive_value (PlaneGraph.mem_pick (hu i))
    have hj (i) : Delta.J ((U i).value x x) = Delta.J (periods u i) :=
      add_right_cancel ((congrFun (hJ y hy) i).trans (Delta.J_patch _ (PlaneGraph.mem_pick (hu i))).symm)
    have hh := classes_eq_of_J_eq (fun i => (U i).pos x x ((U i).covers x)) hv hj
    change V.pointOrbitRank x = (joint k).V.pointOrbitRank (π y)
    rw [hr x,hh,classes_periods u hu,rank_ordinary]
  apply g.finite_optima_of_correspondence S.smooth hA hb he hf hr'
  have hv (Z : Subvariety T.X) (hZ : (Z : Set T.X) ⊆ B) :
      (optima (joint k).V.data.e (inside (hπ.imageClosure Z : Set (power k).X))).Finite := by
    apply hopt _
    · refine closure_minimal ?_ (C.isClosed.preimage (regular_invariants k).continuous)
      rintro _ ⟨y,hy,rfl⟩
      have h := hc _ (hZ hy).2
      rw [jValues,hJ y (hZ hy)] at h
      exact h
    rw [← ((joint k).V.pullback_ranks hπ (power k).smooth Z).2]
    obtain ⟨x,hx,he⟩ := (W.domain_isGreatest Z).1
    exact he.symm.le.trans ((hr' x (hZ hx)).symm.le.trans (ha _ (hZ hx).2))
  exact (hπ.pullback_induction (joint k).V (power k).smooth (Allowed:=fun A => A ⊆ B)
    (P:=fun _ => True) (Q:=fun _ => True) (fun _ _ ha _ hy => Subset.trans hy.1 ha)
    (fun Z hZ => ⟨hπ.exceptional_lt Z,(hπ.exceptional_le Z).trans hZ⟩)
    (fun Z hZ => ⟨hv Z hZ,fun _ _ => trivial⟩) (fun _ _ _ _ _ _ => trivial) hb Subset.rfl).1

theorem finite_over_large_envelope {Y : Subvariety (power k).X} (hd : sdim C ≤ 1)
    (hc : (Y : Set (power k).X) ⊆ invariants k ⁻¹' (C : Set (target k).X))
    (ha : (joint k).V.data.a Y ≤ sdim ((stable_target k).envelope C) + 1) :
    (optima (joint k).V.data.e (inside (Y : Set (power k).X))).Finite := by
  let h := regular_invariants k
  have hY : h.imageClosure Y ≤ C := closure_minimal (image_subset_iff.mpr hc) C.isClosed
  have hi := h.dimension_of_finite_fiberIn Y (fun x => (finite_invariants k x).subset inter_subset_right)
  by_cases he : h.imageClosure Y = C
  swap
  · have hl := sdim_strictMono (target k).smooth.1 (lt_of_le_of_ne hY he)
    exact finite_of_dim_lt_one (joint k).V (by omega)
  have ht : (stable_target k).envelope C ≤ h.imageClosure ((stable k).envelope Y) := by
    apply (stable_target k).envelope_le (h.imageClosure_defined (stable k) (stable_target k)
      (invariants_equivariant k) ((stable k).envelope_defined Y))
    rw [←he]
    exact closure_mono (image_mono ((stable k).le_envelope Y))
  have hb := ((sdim_strictMono (target k).smooth.1).monotone ht).trans (h.sdim_imageClosure_le _)
  rw [he] at hi
  exact ordinary_finite_curve k Y (by omega) (by omega)

theorem zilberPink_of_large_envelope (hr : ∀ x, V.pointOrbitRank x = (classes (fun i => (U i).value x x)).ncard)
    (hd : sdim C ≤ 1) (hc : ∀ x, jValues U x ∈ (C : Set (target k).X))
    (ha : V.data.a (whole S.X) ≤ sdim ((stable_target k).envelope C) + 1) :
    Variation.PullbackZilberPink (A:=S) V :=
  V.pullbackZilberPink_iff.mpr (fun _ hA => finite_modular_input U hr hA (fun x _ => hc x)
    (fun x _ => ((V.domain_isGreatest (whole S.X)).2 ⟨x,mem_univ _,rfl⟩).trans ha)
    (fun _ hy h => finite_over_large_envelope hd hy h))

theorem system_zilberPink (F : Fin k → UpperCharts S.M) (Y : Subvariety (target k).X)
    (hd : sdim Y ≤ 1) (hc : ∀ x, jValues F x ∈ (Y : Set (target k).X))
    (ha : (k:ℤ) ≤ sdim ((stable_target k).envelope Y) + 1) :
    Variation.PullbackZilberPink (A:=S) (system F).V := by
  apply zilberPink_of_large_envelope F (system_rank F) hd hc
  obtain ⟨x,_,he⟩ := ((system F).V.domain_isGreatest (whole S.X)).1
  rw [←he,system_rank]
  have hl : (classes (fun i => (F i).value x x)).ncard ≤ Nat.card (Fin k) :=
    (ncard_image_le (toFinite _)).trans (ncard_le_card _)
  rw [Nat.card_fin] at hl
  omega

end
end ZilberPink.Legendre.DisjointCusp
