import ZilberPink.HeckeDegreeSheet
import ZilberPink.TriangleCuspInvariants

/-!
# A Hecke sheet testing the polynomial equations of a modular curve
-/

namespace ZilberPink.Legendre.DisjointCusp

open Coordinates Set CM.HeckeDegree AffineLine PeriodSquare
noncomputable section

def jpair (x : Plane) : Vec 2 := ![jInvariant (coord x.fst),jInvariant (coord x.snd)]

theorem jpair_fiber (u : Vec 2) : (jpair ⁻¹' {u}).Finite := by
  have hi : Function.Injective coords := fun _ _ h => ProjectiveModel.Product.ext
    (coord_injective (congrFun h 0)) (coord_injective (congrFun h 1))
  refine ((Set.Finite.pi' (fun i => finite_jInvariant_fiber (u i))).preimage hi.injOn).subset ?_
  intro x hx i
  have h : coords x i ≠ 0 ∧ coords x i ≠ 1 := by
    fin_cases i
    · simpa [coords,twice] using coord_notMem x.fst
    simpa [coords,twice] using coord_notMem x.snd
  refine ⟨h.1,h.2,?_⟩
  have he : jpair x i = u i := congrFun hx i
  fin_cases i <;> exact he

theorem uncountable_curve {C : Subvariety Plane} (hd : sdim C = 1) : ¬ (C : Set Plane).Countable := by
  intro hc
  letI := M.t1
  letI := M.locallyCompactSpace_points
  obtain ⟨x,hx,hn⟩ := M.exists_avoiding_countable C (hc.image (fun x : Plane => ({x}:Set Plane))) (by
    rintro _ ⟨x,_,rfl⟩
    refine ⟨isClosed_singleton,fun h => ?_⟩
    have ht := (sdim_strictMono smooth_plane.1).monotone (show C ≤ ZilberPink.point x from h)
    rw [hd,plane.point_dim] at ht
    omega)
  exact hn ⟨{x},⟨x,hx,rfl⟩,rfl⟩

def hit (C : Subvariety Plane) (n : ℕ) : Set Plane :=
  {x ∈ (C : Set Plane) | ∃ z : ℂ, 0 < z.im ∧ sheet n z = jpair x}

theorem exists_sheet {C : Subvariety Plane} (hd : sdim C = 1)
    (hc : ∀ x ∈ (C : Set Plane), PeriodMatch (coord x.fst) (coord x.snd)) :
    ∃ n : ℕ, 0 < n ∧ (C : Set Plane) ⊆ atDet n ∧ ¬ (hit C n).Countable := by
  have he : ∃ n : ℕ, 0 < n ∧ ¬ (hit C n).Countable := by
    by_contra! h
    apply uncountable_curve hd
    refine ((to_countable (Ioi 0)).biUnion h).mono ?_
    intro x hx
    obtain ⟨n,hn,hx'⟩ := (IsogenyHeight.periodMatch_iff_correspondence (coord_notMem x.fst) (coord_notMem x.snd)).mp (hc x hx)
    obtain ⟨l,hl,_,z,hz,he⟩ := sheet_of_correspondence hn hx'
    exact mem_iUnion₂.mpr ⟨l,hl,hx,z,hz,he⟩
  obtain ⟨n,hn,he⟩ := he
  refine ⟨n,hn,?_,he⟩
  by_contra h
  apply he
  have hh := M.finite_proper_curve hd.le (C.isClosed.inter (closed_atDet hn)) inter_subset_left
    (fun he => h (he.trans inter_subset_right))
  refine hh.countable.mono ?_
  rintro x ⟨hx,z,hz,he⟩
  have ht := sheet_correspondence hn hz
  rw [he] at ht
  exact ⟨hx,ht⟩

theorem sheet_extension {C : Subvariety Plane} {n : ℕ} (hc : ¬ (hit C n).Countable)
    {f : Vec 2 → ℂ} (hf : AnalyticOnNhd ℂ (f ∘ sheet n) {z | 0 < z.im})
    (he : ∀ x ∈ (C : Set Plane), f (jpair x) = 0) : ∀ z : ℂ, 0 < z.im → f (sheet n z) = 0 := by
  rcases hf.eqOn_zero_or_eventually_ne_zero_of_preconnected (convex_halfSpace_im_gt 0).isPreconnected with h | h
  · exact fun _ hz => h hz
  let A := {z | f (sheet n z) = 0} ∩ {z | 0 < z.im}
  have ha : A.Countable := (HereditarilyLindelofSpace.isLindelof A).countable_of_isDiscrete
    (isDiscrete_of_codiscreteWithin h)
  exfalso
  apply hc
  refine (ha.biUnion fun z _ => (jpair_fiber (sheet n z)).countable).mono ?_
  rintro x ⟨hx,z,hz,he'⟩
  exact mem_iUnion₂.mpr ⟨z,⟨(congrArg f he').trans (he x hx),hz⟩,he'.symm⟩

theorem sheet_analytic {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : 0 < z.im) : AnalyticAt ℂ (sheet n) z := by
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact ((Delta.modular_J.analytic _ (d_pos hn hz)).comp (analyticAt_const.mul analyticAt_id)).add analyticAt_const
  exact (Delta.modular_J.analytic _ hz).add analyticAt_const

end
end ZilberPink.Legendre.DisjointCusp
