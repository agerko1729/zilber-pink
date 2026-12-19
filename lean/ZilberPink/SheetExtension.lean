import ZilberPink.ExtendedSheets
import ZilberPink.ImageSheets
import ZilberPink.ThinRemovable

/-!
# Extending finite fibers across thin exceptional values

Bounded holomorphic moments extend across the exceptional set.
The moments and projected values of compact lists form a closed
set, so each extended list exists. Recording an additional entry
shows that every point in the closure of the original graph occurs
in that list. The moments retain all multiplicities.
-/

namespace ZilberPink.Coordinates.ProjectedSheets

open ComplexGerms Filter Set
open scoped Topology

variable {n k : ℕ} {S : Set (Vec n)} {x : Vec n} {π : Vec n →L[ℂ] Vec k}
  (L : ProjectedSheets S x π)

private def lists : Set (Fin L.N → Vec n) := {v | ∀ i, v i ∈ S ∩ closure L.V}

private theorem compact_lists : IsCompact L.lists :=
  isCompact_pi_infinite fun _ => L.compact

private theorem mem_fiber {u : Vec k} (hu : u ∈ L.U \ L.E) (i : Fin L.N) :
    L.G i u ∈ S ∩ L.V ∧ π (L.G i u) = u := by
  change L.G i u ∈ {y ∈ S ∩ L.V | π y = u}
  rw [L.assembly.covers hu]
  exact mem_range_self i

private theorem mem_lists {u : Vec k} (hu : u ∈ L.U \ L.E) : (fun i => L.G i u) ∈ L.lists :=
  fun i => ⟨(L.mem_fiber hu i).1.1, subset_closure (L.mem_fiber hu i).1.2⟩

private theorem frequently_good {u : Vec k} (hu : u ∈ L.U) : ∃ᶠ t in 𝓝 u, t ∈ L.U \ L.E := by
  have hd : Dense L.Eᶜ := dense_of_mem_residual (L.thin.meagre.mono L.subset_thin)
  exact ((mem_closure_iff_frequently.mp (hd u)).and_eventually (L.open_U.mem_nhds hu)).mono
    fun _ h => ⟨h.2, h.1⟩

private theorem extend_moments : ∃ H : Vec k → (Fin n → ℕ) → ℂ,
    (∀ b, AnalyticOnNhd ℂ (fun u => H u b) L.U) ∧
    ∀ u ∈ L.U \ L.E, sheetMoments (fun i => L.G i u) = H u := by
  have h (b : Fin n → ℕ) : ∃ f, AnalyticOnNhd ℂ f L.U ∧
      EqOn f (fun u => sheetMoments (fun i => L.G i u) b) (L.U \ L.E) := by
    apply L.thin.exists_analytic_extension L.open_U L.subset_thin (L.assembly.analytic_moments b)
    have hh : Continuous (fun v : Fin L.N → Vec n => sheetMoments v b) :=
      (continuous_apply b).comp continuous_sheetMoments
    obtain ⟨C, hC⟩ := (L.compact_lists.image hh).isBounded.exists_norm_le
    exact fun _ _ => ⟨C, Eventually.of_forall fun u hu => hC _ ⟨_, L.mem_lists hu, rfl⟩⟩
  choose H ha he using h
  exact ⟨fun u b => H b u, ha, fun u hu => funext fun b => (he b hu).symm⟩

/-- The ordering on the good parameters can be retained exactly. -/
theorem exists_continuation :
    ∃ G : Fin L.N → Vec k → Vec n,
      (∀ u ∈ L.U \ L.E, ∀ i, G i u = L.G i u) ∧
      (∀ u ∈ L.U, {y ∈ S ∩ L.V | π y = u} = range (fun i => G i u)) ∧
      ∀ b : Fin n → ℕ, AnalyticOnNhd ℂ (fun u => ∑ i, ∏ j, G i u j ^ b j) L.U := by
  classical
  obtain ⟨H, ha, he⟩ := L.extend_moments
  let q := fun v : Fin L.N → Vec n => (sheetMoments v, fun i => π (v i))
  let r := fun u : Vec k => (H u, fun _ : Fin L.N => u)
  have hq : Continuous q :=
    continuous_sheetMoments.prodMk (continuous_pi fun i => π.continuous.comp (continuous_apply i))
  have hr (u) (hu : u ∈ L.U) : ContinuousAt r u :=
    (continuousAt_pi.mpr fun b => (ha b u hu).continuousAt).prodMk
      (continuousAt_pi.mpr fun _ => continuousAt_id)
  have heq (u) (hu : u ∈ L.U \ L.E) : q (fun i => L.G i u) = r u :=
    Prod.ext (he u hu) (funext fun i => (L.mem_fiber hu i).2)
  have hex (u : Vec k) : ∃ v : Fin L.N → Vec n,
      (u ∈ L.U → v ∈ L.lists ∧ q v = r u) ∧ (u ∈ L.U \ L.E → v = fun i => L.G i u) := by
    by_cases hu : u ∈ L.U
    swap
    · exact ⟨0, fun h => (hu h).elim, fun h => (hu h.1).elim⟩
    by_cases hv : u ∈ L.U \ L.E
    · exact ⟨_, fun _ => ⟨L.mem_lists hv, heq u hv⟩, fun _ => rfl⟩
    have h : r u ∈ q '' L.lists :=
      (L.compact_lists.image hq).isClosed.mem_of_frequently_of_tendsto
        ((L.frequently_good hu).mono fun t ht => ⟨_, L.mem_lists ht, heq t ht⟩) (hr u hu).tendsto
    obtain ⟨v, hm, heq⟩ := h
    exact ⟨v, fun _ => ⟨hm, heq⟩, fun h => (hv h).elim⟩
  choose G hG hgood using hex
  have hmoment (u) (hu : u ∈ L.U) : sheetMoments (G u) = H u := congrArg Prod.fst (hG u hu).2
  refine ⟨fun i u => G u i, fun u hu i => congrFun (hgood u hu) i, ?_, ?_⟩
  · intro u hu
    apply Subset.antisymm
    · rintro y ⟨hy, hp⟩
      let A := ⋃ i : Fin L.N, (fun v => (q v, v i)) '' L.lists
      have hA : IsClosed A := isClosed_iUnion_of_finite fun i =>
        (L.compact_lists.image (hq.prodMk (continuous_apply i))).isClosed
      have hyU : π y ∈ L.U := hp.symm ▸ hu
      have ht : ContinuousAt (fun z : Vec n => (r (π z), z)) y :=
        ((hr (π y) hyU).comp π.continuous.continuousAt).prodMk continuousAt_id
      have hm : (r (π y), y) ∈ A := by
        apply hA.mem_of_frequently_of_tendsto _ ht.tendsto
        refine (mem_closure_iff_frequently.mp (L.dense y hy hyU)).mono ?_
        rintro z ⟨hz, hz'⟩
        have h : z ∈ range (fun i => L.G i (π z)) := by
          rw [← L.assembly.covers hz']
          exact ⟨hz, rfl⟩
        obtain ⟨i, hi⟩ := h
        exact mem_iUnion.mpr ⟨i, _, L.mem_lists hz', Prod.ext (heq _ hz') hi⟩
      rw [hp] at hm
      obtain ⟨i, v, _, hv⟩ := mem_iUnion.mp hm
      have hv' : q v = r u := congrArg Prod.fst hv
      have hqeq : sheetMoments v = sheetMoments (G u) :=
        congrArg Prod.fst (hv'.trans (hG u hu).2.symm)
      obtain ⟨e, he⟩ := exists_perm_of_sheetMoments hqeq
      exact ⟨e i, (congrFun he i).symm.trans (congrArg Prod.snd hv)⟩
    · rintro y ⟨i, rfl⟩
      have hm := (hG u hu).1 i
      have hp : π (G u i) = u := congrFun (congrArg Prod.snd (hG u hu).2) i
      exact ⟨⟨hm.1, L.no_boundary _ hm (hp.symm ▸ hu)⟩, hp⟩
  · intro b u hu
    apply (ha b u hu).congr
    exact (L.open_U.eventually_mem hu).mono fun t ht => (congrFun (hmoment t ht) b).symm

theorem exists_extended_sheets_eq :
    ∃ A : ExtendedSheets S x π, A.U = L.U ∧ A.V = L.V ∧ A.N = L.N := by
  obtain ⟨G, he, hc, ha⟩ := L.exists_continuation
  have hi (u) (hu : u ∈ L.U) : ∃ᶠ t in 𝓝 u, Function.Injective (fun i => G i t) := by
    apply frequently_frequently_nhds.mp
    refine (L.frequently_good hu).mono fun t ht => ?_
    refine ((L.assembly.frequently_injective ht).and_eventually (L.open_diff.mem_nhds ht)).mono ?_
    intro v hv
    rw [funext (he v hv.2)]
    exact hv.1
  exact ⟨⟨L.U, L.V, L.open_U, L.convex_U, L.center_U, L.open_V, L.center_V, L.bounded_V,
    L.compact, L.no_boundary, L.isolates, L.N, G, hc, ha, hi⟩, rfl, rfl, rfl⟩

include L in
theorem exists_extended_sheets : Nonempty (ExtendedSheets S x π) :=
  let ⟨A, _⟩ := L.exists_extended_sheets_eq
  ⟨A⟩

end ZilberPink.Coordinates.ProjectedSheets

namespace ZilberPink.Coordinates.CompactImagePresentation

open Set

variable {n k : ℕ} {S : Set (Vec n)} {x : Vec n} {π : Vec n →L[ℂ] Vec k}
  {P : CompactImagePresentation S x k}

theorem Good.exists_extended_sheets_cover (h : P.Good π) :
    ∃ A : ExtendedSheets S x π, ∀ y ∈ S ∩ closure A.V, ∃ i, y ∈ (P.F i).f '' P.K i := by
  obtain ⟨L, _, hc⟩ := h.exists_sheets_cover
  obtain ⟨A, _, he, _⟩ := L.exists_extended_sheets_eq
  exact ⟨A, by rwa [he]⟩

theorem Good.exists_extended_sheets (h : P.Good π) : Nonempty (ExtendedSheets S x π) :=
  let ⟨A, _⟩ := h.exists_extended_sheets_cover
  ⟨A⟩

end ZilberPink.Coordinates.CompactImagePresentation
