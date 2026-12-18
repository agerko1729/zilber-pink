import ZilberPink.GenericImmersion
import ZilberPink.OrbitEquations
import ZilberPink.RegularMaxima
import ZilberPink.RegularSheet

/-!
# Isolating a special subvariety on a regular sheet

One marked group controls the closure of the sheet near the
center. On that closure, the orbit equations and Zariski
isolation confine the central fiber to the smaller subvariety.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
    {Z Y : Subvariety X} {i x : X}

/-- The number of analytic equations is exactly the difference
of the two orbit dimensions. -/
theorem exists_isolating_sheet (hs : M.Smooth)
    (hle : Z ≤ Y) (hx : V.Isolated Z i x) :
    ∃ (A : M.RegularSheet Y x) (k : ℕ) (F : X → Vec k),
      M.GermAnalytic F x ∧ (k : ℤ) = V.data.a Y - V.data.a Z ∧
      M.Near x (fun y => M.point y ∈ closure A.S → F y = F x → y ∈ (Z : Set X)) := by
  obtain ⟨hxZ, hi, _, hxrank, D, hD, hxD, hsub⟩ := hx
  obtain ⟨E, hE, hn, hp⟩ := M.generic_immersedPlot Y
  obtain ⟨z, _, hj, _, _, _, hleG, hr, hcl⟩ := V.regular_control_max hs (hle hxZ) hi hE hn hp
  let G := V.markedGroup i z
  have hG : RationalGroup G := V.markedGroup_rational hj
  change Filtered.rank (parabolicSpace V.label (V.H i x)) (lieSpace hG) = V.data.a Y at hr
  let S := V.orbitSheet Y i G E
  have hplots : M.Near x (fun y => M.point y ∈ closure S → y ∉ E →
      ∃ P : M.ImmersedPlot Y y (Order.height Y).toNat,
        ∀ᶠ t in 𝓝 0, M.point (P.g t) ∈ closure S) := by
    refine (V.openPatch i x hi).mono fun y hy hycl hyE => ?_
    have hyS := V.mem_orbitSheet_of_mem_closure hp hy hyE hycl
    obtain ⟨P⟩ := hp y hyS.1 hyE
    refine ⟨P, ?_⟩
    have h := V.near_orbitSheet hE hyS
    filter_upwards [P.plot.eventually_of_near (P.center.symm ▸ h), P.lands] with t ht htY
    exact subset_closure (ht htY)
  let A : M.RegularSheet Y x := ⟨S, E, hE, fun _ h => h.2.1, hcl, hplots⟩
  obtain ⟨k, F, hf, h₀, hk, he⟩ := V.exists_orbit_equations hs hi hG hleG
  rw [hr, hxrank] at hk
  refine ⟨A, k, F, hf, hk, ?_⟩
  refine ((V.openPatch i x hi).and (he.and (M.near_of_isOpen hD.isOpen_compl hxD))).mono
    fun y hy hyA hyF => ?_
  have hg := V.markedGroup_subset_of_mem_closure_orbitSheet hs hG hy.1 hyA
  exact (hsub ((hy.2.1 hg).mp (hyF.trans h₀))).resolve_right hy.2.2

end ZilberPink.Coordinates.Variation
