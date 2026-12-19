import ZilberPink.PeriodExcessGeneric
import ZilberPink.UFIsolatedRank

/-!
# Uniform bound on excess fiber dimension outside a proper algebraic subset
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

open Module ProjectiveModel

variable (V : Variation M r) (hs : M.Smooth)
include hs

theorem subperiod_fiber_bound {Y : Subvariety X} (hx : x ∈ (Y : Set X)) {j : Fin n}
    {l : ℕ} (q : Fin l → Fin n) (hj : M.rep x j ≠ 0)
    (hi : M.Near x (fun u => u ∈ V.flagFiber x x → M.chart j u ∘ q = M.chart j x ∘ q → u = x)) :
    sdim Y - V.data.p Y ≤ (l:ℤ) := by
  obtain ⟨L⟩ := hs.2.exists_local_plot x
  obtain ⟨H,hH,he⟩ := V.exists_flag_coordinates_iff L (V.covers x)
  let Q := (PeriodExcess.select q) ∘ M.chart j
  have hQ : M.GermAnalytic Q x := (M.germAnalytic_chart hj).comp ((PeriodExcess.select q).analyticAt _)
  have h : M.Near x (fun u => u ∈ (Y : Set X) → H u = H x → Q u = Q x → u = x) :=
    (hi.and he).mono fun _ h _ hu => h.1 (h.2.1.mp hu)
  obtain ⟨y,B,⟨hy,he'⟩,hr⟩ := exists_full_rank_on hx hH hQ h ((V.openPatch x x (V.covers x)).and he)
  have hb := B.center.symm ▸ hy
  obtain ⟨C,hc⟩ := V.transversality x _ B.g B.plot (B.plot.eventually_of_near (V.openPatch _ _ hb))
  rw [he'.2 _ _ _ B.center B.plot hc] at hr
  have hle := V.flagRank_le_period B.plot B.lands hb hc
  unfold sdim
  omega

/-- A single Zariski open works for every irreducible closed subvariety,
with no smoothness or specialness hypothesis on it. -/
theorem exists_open_fiber_bound :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ ∀ Y : Subvariety X, ((Y : Set X) ∩ U).Nonempty →
      sdim Y - V.data.p Y ≤ sdim (whole X) - V.data.p (whole X) := by
  obtain ⟨z⟩ := (inferInstance : Nonempty X)
  obtain ⟨l,j,q,U,hl,ho,hn,hi⟩ := V.exists_separating_open hs le_rfl (V.monodromy_domainLevel hs z)
    (fun _ ⟨γ,hγ⟩ => hγ ▸ V.transportChange_isometry γ) (fun _ ⟨γ,hγ⟩ => hγ ▸ V.transportChange_integral γ)
  refine ⟨U,ho,hn,fun Y ⟨y,hy,hU⟩ => ?_⟩
  rw [← hl]
  exact V.subperiod_fiber_bound hs hy q (hi y hU).1 (hi y hU).2
end
end ZilberPink.Coordinates.Variation
