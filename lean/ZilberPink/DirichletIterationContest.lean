import ZilberPink.DirichletIterationSelect
import ZilberPink.DirichletIterationExcess

/-!
# Starting the iteration from finitely many almost optimal competitors
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Function Matrix Filter Set Hermitian Cut MeasureTheory Metric
open scoped Topology ContDiff
noncomputable section

variable {α F Ω : Type} [Fintype α] [Group F] [TopologicalSpace Ω] [Nonempty Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {K W U : Set ℂ} (B : Deformation U)
    {e : ℂ → ℝ} {τ M ε b : ℝ}

theorem seed_of_competitors (ho : IsOpen U) (hw : IsCompact W) (hu : W ⊆ U)
    (he : ContinuousOn e W) (he0 : ∀ t ∈ W, 0 ≤ e t)
    (hc : IsCompact K) (hk : K ⊆ X.base) (hn : volume (frontier K) = 0)
    (P : α → Packet X ρ K) (k : α) (hconst : ∀ t, ((P k).metric t).value = ((P k).metric 0).value)
    (hA : ∀ j, AgreesOutside ((P j).metric 0) ((P k).metric 0) (interior K))
    (hi : IntegrableOn ((P k).metric 0).baseDensity X.base) (hτ : τ ∈ Icc 0 1)
    (hs : ∀ t ∈ W, (B.reference ((P k).metric 0) t).total ((B.covers X t).base \ B.domains K t) ≤ τ)
    (hM : ∀ j t, (P j).price Deformation.still t ≤ M)
    (hbest : ∀ t ∈ W, ∃ j, (P j).price B t + τ - e t < b)
    (hε : volume.real W * b < ε) :
    Nonempty (Seed B X ρ W e ε (volume.real W*M+1)) := by
  classical
  let O := fun j => thickening 1 W ∩ interior {t | t ∈ W → (P j).price B t + τ - e t < b}
  let V := cthickening 1 W
  have hV : IsCompact V := hw.cthickening
  have hO (j : α) : IsOpen (O j) := isOpen_thickening.inter isOpen_interior
  have hsub (j : α) : O j ⊆ V := inter_subset_left.trans (thickening_subset_cthickening _ _)
  have hcov (t : ℂ) (ht : t ∈ W) : ∃ j ∈ Finset.univ, t ∈ O j := by
    obtain ⟨j,hj⟩ := hbest t ht
    have hv : ContinuousOn (fun x => (P j).price B x + τ - e x) W :=
      ((((P j).continuousOn_price B hc hk hn ho).mono hu).add continuousOn_const).sub he
    have hh : ∀ᶠ y in 𝓝[W] t, (P j).price B y + τ - e y < b := (hv t ht).eventually (gt_mem_nhds hj)
    exact ⟨j,Finset.mem_univ _,self_subset_thickening zero_lt_one _ ht,
      mem_interior_iff_mem_nhds.mpr (eventually_nhdsWithin_iff.mp hh)⟩
  obtain ⟨Q,hQ,⟨C,hC⟩,hout,hin⟩ := select_packets P O k hc hk hO hA hM Finset.univ
  have htail (n : ℕ) (t : ℂ) (ht : t ∉ V) : ((Q n).metric t).value = ((P k).metric t).value :=
    hout n t fun j _ hx => ht (hsub j hx)
  let f := fun n => (Q n).price Deformation.still
  let g := fun n t => (Q n).price B t + τ - e t
  have hf (n : ℕ) : Continuous (f n) := continuousOn_univ.mp
    ((Q n).continuousOn_price Deformation.still hc hk hn isOpen_univ)
  have hfk (n : ℕ) (j : α) (t : ℂ) (ht : ((Q n).metric t).value = ((P j).metric t).value) : f n t ≤ M :=
    ((Q n).price_congr (P j) Deformation.still hc hk ht).le.trans (hM j t)
  have hlim (t : ℂ) : ∀ᶠ n in atTop, f n t ≤ M := by
    by_cases ha : ∃ j ∈ Finset.univ, t ∈ O j
    · obtain ⟨j,_,_,hj⟩ := hin t ha
      exact hj.mono fun _ hn' => hfk _ j _ hn'
    push Not at ha
    exact .of_forall fun n => hfk n k t (hout n t ha)
  have hfm := eventual_translates hw hV hf hC (fun n t ht => hfk n k t (htail n t ht))
    (fun t _ => hlim t) zero_lt_one
  have hg (n : ℕ) : ContinuousOn (g n) W :=
    ((((Q n).continuousOn_price B hc hk hn ho).mono hu).add continuousOn_const).sub he
  have hgc (n : ℕ) (t : ℂ) (ht : t ∈ W) : g n t ≤ 2*C+1 := by
    unfold g
    linarith only [(Q n).price_le B hc hk t,hC n t,he0 t ht,hτ.2]
  have hgl (t : ℂ) (ht : t ∈ W) : ∀ᶠ n in atTop, g n t ≤ b := by
    obtain ⟨j,_,hj,hj'⟩ := hin t (hcov t ht)
    have ha : (P j).price B t + τ - e t < b := interior_subset hj.2 ht
    filter_upwards [hj'] with n hn'
    unfold g
    rw [(Q n).price_congr (P j) B hc hk hn']
    exact ha.le
  obtain ⟨n,hm,hb⟩ := (hfm.and (eventual_integral hw hg hgc hgl (sub_pos.mpr hε))).exists
  have ht : (Q n).Repeats := (Q n).repeats_of_outside hV _ (fun t hy => (htail n t hy).trans (hconst t))
  exact ⟨⟨K,hc,hk,hn,Q n,ht,(P k).metric 0,(hQ n).mono interior_subset,hi,τ,hτ,hs,
    hb.trans_eq (by ring),hm⟩⟩

end
end ZilberPink.Energy.Dirichlet.Weighted
