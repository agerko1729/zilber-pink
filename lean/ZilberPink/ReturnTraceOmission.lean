import ZilberPink.ADCGraph
import ZilberPink.ADCMeromorphic
import ZilberPink.PeriodFactorCofinite

/-!
# Holomorphic scalar maps on an algebraic base omitting an open disk

The disk argument of ACHOmission yields meromorphic ends
and hence an algebraic graph. Its projection is finite or cofinite.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {f : X → ℂ}

theorem meromorphicEnds_of_nondense (ha : ∀ x, M.GermAnalytic f x) (hn : ¬ Dense (range f)) :
    M.MeromorphicEnds f := by
  obtain ⟨c,hc⟩ := not_forall.mp hn
  obtain ⟨ε,hε,hc'⟩ := Metric.mem_nhds_iff.mp (isClosed_closure.isOpen_compl.mem_nhds hc)
  have hb (x) : ε ≤ ‖f x - c‖ :=
    le_of_not_gt fun hh => hc' (by simpa [dist_eq_norm] using hh) (subset_closure (mem_range_self x))
  intro g hg _
  have h (t) (ht : t ∈ Energy.Hermitian.finiteEnd 0 1) : AnalyticAt ℂ (f ∘ g) t := by
    obtain ⟨j,hj,k,hk,he⟩ := ha (g t)
    apply (hk.comp_of_eq ((hg t ht).analytic_chart hj) rfl).congr
    have hh := (M.eventually_point_iff (g t) (fun x => f (M.value x) = k (M.chart j (M.value x)))).mpr he
    exact ((hg t ht).continuousAt.eventually hh).mono fun _ h' => h'.symm
  have hm : MeromorphicAt (fun t => (f (g t) - c)⁻¹) 0 := by
    refine Fuchsian.PowerBoundAt.meromorphicAt ⟨0,ε⁻¹,?_⟩ ?_
    · exact .of_forall fun t => by simpa only [pow_zero,one_mul,norm_inv] using inv_anti₀ hε (hb (g t))
    filter_upwards [eventually_mem_unitDisk] with t ht
    exact ((h t ht).sub analyticAt_const).inv (norm_pos_iff.mp (hε.trans_le (hb (g t)))) |>.differentiableAt
  exact (hm.inv.add (MeromorphicAt.const c 0)).congr (.of_forall fun _ => by simp)

theorem finite_range_of_nondense (ha : ∀ x, M.GermAnalytic f x) (hn : ¬ Dense (range f)) :
    (range f).Finite := by
  let L := AffineLine.model ∅
  let g := (Product.snd : M.Product L → AffineLine.Space ∅)
  let G := M.scalarGraph f
  have h := (M.regular_snd L).finite_or_cofinite_image (AffineLine.sdim_whole ∅).le
    (isClosed_scalarGraph ha (meromorphicEnds_of_nondense ha hn))
  have he : g '' G = AffineLine.coord ⁻¹' range f := by
    ext y
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t.fst,ht⟩
    rintro ⟨x,hx⟩
    exact ⟨⟨x,y⟩,hx,rfl⟩
  have hu : Function.Surjective (AffineLine.coord (F := ∅)) := fun z => ⟨AffineLine.of z (by simp),rfl⟩
  change (g '' G).Finite ∨ (g '' G)ᶜ.Finite at h
  rw [he,← preimage_compl] at h
  rcases h with h|h
  · simpa only [hu.image_preimage] using h.image AffineLine.coord
  have ht : (range f)ᶜ.Finite := by simpa only [hu.image_preimage] using h.image AffineLine.coord
  exact (hn (by simpa only [compl_compl] using ht.countable.dense_compl ℂ)).elim

end ZilberPink.Coordinates.ProjectiveModel
