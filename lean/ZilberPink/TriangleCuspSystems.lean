import ZilberPink.TriangleCuspInvariants

/-!
# An arbitrary base with modular invariants on a nonarithmetic curve

The finite correspondence of Legendre lifts transfers the bound to
pointwise presentations by upper-half-plane charts. The base may
have positive-dimensional fibers and need not be arithmetic.
-/

namespace ZilberPink.Legendre.TriangleCusp

open Set Coordinates ModelObj AffineLine Factors
noncomputable section

variable {S : ModelObj} {k r : ℕ} {V : Variation S.M r}
    (U : Fin k → UpperCharts S.M) {C : Subvariety (target k).X}

def jValues (x : S.X) : (target k).X := into (fun i => (U i).jValue x)

theorem finite_optima_of_modular_curve (hr : ∀ x, V.pointOrbitRank x = (classes (fun i => (U i).value x x)).ncard)
    (hn : ¬ Chow.DefinedOverAlgebraics (target k).M.chow (C : Set (target k).X)) (hd : sdim C ≤ 1)
    {A : Set S.X} (hA : IsClosed A) (hc : ∀ x ∈ A, jValues U x ∈ (C : Set (target k).X))
    (ha : ∀ x ∈ A, V.pointOrbitRank x ≤ 3) : (optima V.data.e (inside A)).Finite := by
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
    apply finite_over_curve hn hd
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

theorem zilberPink_of_modular_curve (hr : ∀ x, V.pointOrbitRank x = (classes (fun i => (U i).value x x)).ncard)
    (hn : ¬ Chow.DefinedOverAlgebraics (target k).M.chow (C : Set (target k).X)) (hd : sdim C ≤ 1)
    (hc : ∀ x, jValues U x ∈ (C : Set (target k).X)) (ha : V.data.a (whole S.X) ≤ 3) :
    Variation.PullbackZilberPink (A:=S) V :=
  V.pullbackZilberPink_iff.mpr (fun _ hA => finite_optima_of_modular_curve U hr hn hd hA (fun x _ => hc x)
    (fun x _ => ((V.domain_isGreatest (whole S.X)).2 ⟨x,mem_univ _,rfl⟩).trans ha))

theorem three_system_zilberPink (F : Fin 3 → UpperCharts S.M) (Y : Subvariety (target 3).X)
    (hn : ¬ Chow.DefinedOverAlgebraics (target 3).M.chow (Y : Set (target 3).X)) (hd : sdim Y ≤ 1)
    (hc : ∀ x, jValues F x ∈ (Y : Set (target 3).X)) : Variation.PullbackZilberPink (A:=S) (system F).V := by
  apply zilberPink_of_modular_curve F (system_rank F) hn hd hc
  obtain ⟨x,_,he⟩ := ((system F).V.domain_isGreatest (whole S.X)).1
  rw [←he,system_rank]
  have hl : (classes (fun i => (F i).value x x)).ncard ≤ Nat.card (Fin 3) :=
    (ncard_image_le (toFinite _)).trans (ncard_le_card _)
  rw [Nat.card_fin] at hl
  exact_mod_cast hl

end
end ZilberPink.Legendre.TriangleCusp
