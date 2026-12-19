import ZilberPink.RationalPowerInvariants
import ZilberPink.EAMaximal
import ZilberPink.FMEquivalence

/-!
# Finite monodromy orbits and the infinitesimal action
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {z : X} {v : Vec r}

/-- The monodromy Lie algebra annihilates each finite-orbit vector,
including vectors with arbitrary complex coefficients. -/
theorem FiniteMonodromyOrbit.lie_mulVec (hv : V.FiniteMonodromyOrbit z v)
    {T : Mat r} (ht : T ∈ lieSpace (V.rational_algebraicMonodromy z)) : T.mulVec v = 0 := by
  classical
  obtain ⟨f,hf,hm,hd⟩ := ht
  funext i
  let s := (hv.image (fun x => x i)).toFinset
  have hr : FrameRegular (fun A : Mat r => A.mulVec v i) :=
    FrameRegular.sum Finset.univ fun j => (FrameRegular.entry i j).mul (FrameRegular.const (v j))
  have hq : FrameRegular (fun A : Mat r => ∏ c ∈ s, (A.mulVec v i + (-c))) :=
    FrameRegular.prod s fun c => hr.add (FrameRegular.const (-c))
  have hs (A : Mat r) (hA : A ∈ V.algebraicMonodromy z) : A.mulVec v i ∈ s := by
    have hp : (∏ c ∈ s, (A.mulVec v i + (-c))) = 0 := by
      refine hq.zero_of_mem_closure (by rintro _ ⟨e,_,rfl⟩; exact e.det_left_ne_zero) ?_ hA
      rintro _ ⟨e,he,rfl⟩
      have hc : e.l.mulVec v i ∈ s := (Set.Finite.mem_toFinset _).mpr ⟨_,⟨e,he,rfl⟩,rfl⟩
      exact Finset.prod_eq_zero hc (add_neg_cancel _)
    obtain ⟨c,hc,he⟩ := Finset.prod_eq_zero_iff.mp hp
    rw [← sub_eq_add_neg,sub_eq_zero] at he
    rwa [he]
  have hd' : HasDerivAt (fun t => (f t).mulVec v i) (T.mulVec v i) 0 := by
    change HasDerivAt (fun t => ∑ j, f t i j * v j) (∑ j, T i j * v j) 0
    apply HasDerivAt.fun_sum
    intro j _
    apply HasDerivAt.mul_const
    rw [← (hd i j).2]
    exact (hd i j).1.differentiableAt.hasDerivAt
  have hn : ∀ᶠ t in 𝓝 0, (f t).mulVec v i ∉ s.erase (v i) := by
    have ha : ((s.erase (v i) : Finset ℂ) : Set ℂ)ᶜ ∈ 𝓝 ((f 0).mulVec v i) :=
      (s.erase (v i)).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp [hf])
    exact hd'.continuousAt ha
  have he : (fun t => (f t).mulVec v i) =ᶠ[𝓝 0] (fun _ => v i) := by
    filter_upwards [hm,hn] with t hmt hnt
    exact Classical.byContradiction fun h => hnt (Finset.mem_erase.mpr ⟨h,hs _ hmt⟩)
  rw [← hd'.deriv,he.deriv_eq,deriv_const,Pi.zero_apply]

theorem NoMonodromyInvariants.eq_zero (h : V.NoMonodromyInvariants z)
    (hv : V.FiniteMonodromyOrbit z v) : v = 0 :=
  h v (fun _ ht => hv.lie_mulVec ht)

variable [IrreducibleSpace X]

theorem NoMonodromyInvariants.at_point (h : V.NoMonodromyInvariants z) (x : X) :
    V.NoMonodromyInvariants x := by
  obtain ⟨γ,_⟩ := V.exists_referenceTransport x z
  let e := V.transportChange γ
  intro v hv
  have he : e.v.mulVec v = 0 := by
    apply h
    intro T ht
    have hh := hv _ (e.maps_lie (V.transport_maps_algebraicMonodromy γ) ht)
    change (e.l * T * e.v).mulVec v = 0 at hh
    have hh' := congrArg e.v.mulVec hh
    simpa only [Matrix.mulVec_mulVec,← Matrix.mul_assoc,e.vl,Matrix.one_mul,Matrix.mulVec_zero] using hh'
  have hh := congrArg e.l.mulVec he
  simpa only [Matrix.mulVec_mulVec,e.lv,Matrix.one_mulVec,Matrix.mulVec_zero] using hh

theorem NoMonodromyInvariants.period_pos (h : V.NoMonodromyInvariants z)
    (hs : M.Smooth) (hr : 0 < r) : 0 < V.data.p (whole X) := by
  by_contra! ha
  have hp : V.data.p (whole X) = 0 := le_antisymm ha (Int.natCast_nonneg _)
  have hv : V.FiniteMonodromyOrbit z (fun _ => 1) := (V.finite_monodromy_of_period_zero hs hp z).image _
  exact one_ne_zero (congrFun (h.eq_zero hv) ⟨0,hr⟩)

theorem NoMonodromyInvariants.noFixedSubsystem (h : V.NoMonodromyInvariants z)
    (hs : M.Smooth) : V.NoFixedSubsystem := by
  intro s E D hp
  apply E.space_eq_bot_iff.mp
  apply bot_unique
  rintro _ ⟨u,rfl⟩
  apply h.eq_zero
  refine ((D.variation.finite_monodromy_of_period_zero hs hp z).image
    (fun e => E.A.mulVec (e.l.mulVec u))).subset ?_
  rintro _ ⟨_,⟨γ,rfl⟩,rfl⟩
  refine ⟨_,⟨γ,rfl⟩,?_⟩
  change E.A.mulVec ((D.variation.transportChange γ).l.mulVec u) =
    (V.transportChange γ).l.mulVec (E.A.mulVec u)
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,D.intertwine_transport]

end
end ZilberPink.Coordinates.Variation
