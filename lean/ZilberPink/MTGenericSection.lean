import ZilberPink.MTPullback
import ZilberPink.GenericProjection

/-!
# Generic sections of maps regular in affine charts

On a dense Zariski open of the source subvariety, each point
lies on a local section over the image closure. The affine
coordinates of the section extend holomorphically to the
ambient target chart.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial
open scoped Topology

variable {T : Type} [TopologicalSpace T] {m : ℕ} {N : ProjectiveModel T m}

private theorem prime_ratios {I : Type} {i : Fin m} {U : Set T} {Y : Subvariety T}
    (ho : IsOpen U) (hne : ((Y : Set T) ∩ U).Nonempty) (hi : ∀ y ∈ U, N.rep y i ≠ 0)
    {v : T → I → ℂ}
    (hv : ∀ j, ∃ P D : MvPolynomial (Fin m) ℂ, ∀ y ∈ U, eval (N.chart i y) D ≠ 0 ∧
      v y j = eval (N.chart i y) P / eval (N.chart i y) D) :
    (MvPolynomial.vanishingIdeal ℂ (v '' ((Y : Set T) ∩ U))).IsPrime := by
  have h := ratio_of_polynomial U (N.chart i) v hv
  have closed (p : MvPolynomial I ℂ) : ∃ A : Set T, IsClosed A ∧
      ∀ y ∈ U, eval (v y) p = 0 ↔ y ∈ A := by
    obtain ⟨P, D, hD⟩ := h p
    refine ⟨_, N.isClosed_chart_equation i P, fun y hy => ?_⟩
    rw [(hD y hy).2, div_eq_zero_iff, or_iff_left (hD y hy).1]
    exact ⟨fun h _ => h, fun h => h (hi y hy)⟩
  constructor
  · intro he
    have h₁ : 1 ∈ MvPolynomial.vanishingIdeal ℂ (v '' ((Y : Set T) ∩ U)) := by rw [he]; trivial
    obtain ⟨y, hy⟩ := hne
    exact one_ne_zero ((map_one _).symm.trans (h₁ _ ⟨y, hy, rfl⟩))
  · intro p q hpq
    obtain ⟨A, ha, hp⟩ := closed p
    obtain ⟨B, hb, hq⟩ := closed q
    have hsub : (Y : Set T) ∩ U ⊆ A ∪ B := by
      intro t ht
      have hh : eval (v t) (p * q) = 0 := hpq _ ⟨t, ht, rfl⟩
      rw [map_mul, mul_eq_zero, hp t ht.2, hq t ht.2] at hh
      exact hh
    have hd := subset_closure_inter_of_isPreirreducible_of_isOpen Y.isIrreducible.2 ho hne
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp Y.isIrreducible.2 A B ha hb
      (hd.trans (closure_minimal hsub (ha.union hb))) with hA | hB
    · left
      rintro _ ⟨t, ht, rfl⟩
      exact (hp t ht.2).mpr (hA ht.1)
    · right
      rintro _ ⟨t, ht, rfl⟩
      exact (hq t ht.2).mpr (hB ht.1)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {f : T → X}

theorem RegularInCharts.generic_chart_section (hf : N.RegularInCharts M f) (Y : Subvariety T) :
    ∃ E : Set T, IsClosed E ∧ ¬ (Y : Set T) ⊆ E ∧ ∀ y ∈ (Y : Set T), y ∉ E →
      ∃ (i : Fin m) (j : Fin n) (q : Vec n → Vec m),
      N.rep y i ≠ 0 ∧ M.rep (f y) j ≠ 0 ∧ AnalyticAt ℂ q (M.chart j (f y)) ∧
      q (M.chart j (f y)) = N.chart i y ∧
      M.Near (f y) (fun b => b ∈ (hf.imageClosure Y : Set X) → M.rep b j ≠ 0 ∧
        ∃ a ∈ (Y : Set T), N.rep a i ≠ 0 ∧ N.chart i a = q (M.chart j b) ∧ f a = b) := by
  obtain ⟨a, ha⟩ := Y.isIrreducible.nonempty
  obtain ⟨U, i, j, P, D, ho, haU, hr⟩ := hf a
  let w (t : T) := Sum.elim (N.chart i t) (M.chart j (f t))
  let G := w '' ((Y : Set T) ∩ U)
  have hne : ((Y : Set T) ∩ U).Nonempty := ⟨a, ha, haU⟩
  have hw : ∀ k, ∃ p q : MvPolynomial (Fin m) ℂ, ∀ t ∈ U,
      eval (N.chart i t) q ≠ 0 ∧ w t k = eval (N.chart i t) p / eval (N.chart i t) q := by
    rintro (k | k)
    · exact ⟨MvPolynomial.X k, 1, fun t _ => by simp [w]⟩
    · exact ⟨P k, D k, fun t ht => (hr t ht).2.2 k⟩
  have hG : (MvPolynomial.vanishingIdeal ℂ G).IsPrime := prime_ratios ho hne (fun t ht => (hr t ht).1) hw
  let l : Fin m → Fin m ⊕ Fin n := Sum.inl
  let r : Fin n → Fin m ⊕ Fin n := Sum.inr
  obtain ⟨p, hp, hsec⟩ := Elimination.generic_section hG r Sum.inr_injective
  rw [mem_vanishingIdeal_iff] at hp
  push Not at hp
  obtain ⟨_, ⟨b, hb, rfl⟩, hp⟩ := hp
  obtain ⟨c, d, hcd⟩ := ratio_of_polynomial U (N.chart i) w hw p
  let E := Uᶜ ∪ {t | N.rep t i ≠ 0 → eval (N.chart i t) c = 0}
  have hn : ¬ (Y : Set T) ⊆ E := by
    intro h
    have hc := (h hb.1).resolve_left (fun h => h hb.2)
    change eval (w b) p ≠ 0 at hp
    exact hp (by rw [(hcd b hb.2).2, hc (hr b hb.2).1, zero_div])
  refine ⟨E, ho.isClosed_compl.union (N.isClosed_chart_equation i c), hn, fun y hy' hyE => ?_⟩
  have hy : y ∈ (Y : Set T) ∩ U := ⟨hy', Classical.byContradiction (fun h => hyE (.inl h))⟩
  have hpy : eval (w y) p ≠ 0 := by
    rw [(hcd y hy.2).2]
    exact div_ne_zero (fun h => hyE (.inr (fun _ => h))) (hcd y hy.2).1
  obtain ⟨L, hL, h₀, he⟩ := hsec (w y) ⟨y, hy, rfl⟩ hpy
  have hd := subset_closure_inter_of_isPreirreducible_of_isOpen Y.isIrreducible.2 ho hne
  have htarg (b : X) (hb : b ∈ (hf.imageClosure Y : Set X)) (hj : M.rep b j ≠ 0) :
      M.chart j b ∈ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ ((fun x => x ∘ r) '' G)) := by
    intro p hp
    let A := {x | M.rep x j ≠ 0 → eval (M.chart j x) p = 0}
    have hc : IsClosed A := M.isClosed_chart_equation j p
    have hsub : (Y : Set T) ∩ U ⊆ f ⁻¹' A := by
      intro t ht _
      exact hp _ ⟨w t, ⟨t, ht, rfl⟩, rfl⟩
    have hm : f '' (Y : Set T) ⊆ A := image_subset_iff.mpr
      (hd.trans (closure_minimal hsub (hc.preimage hf.continuous)))
    exact closure_minimal hm hc hb hj
  have hi := (hr y hy.2).1
  have hj := (hr y hy.2).2.1
  have hY : ∃ t ∈ (Y : Set T), N.rep t i ≠ 0 := ⟨y, hy.1, hi⟩
  have hsrc (z : Fin m ⊕ Fin n → ℂ) (hz : z ∈ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ G)) :
      z ∘ l ∈ PrimeChart.locus (N.chartPrime i Y hY) := by
    intro p hp
    rw [← eval_rename]
    apply hz
    rintro _ ⟨t, ht, rfl⟩
    change eval (w t) (rename l p) = 0
    rw [eval_rename]
    exact (N.mem_chartPrime i Y hY p).mp hp t ht.1 (hr t ht.2).1
  have hgraph (z : Fin m ⊕ Fin n → ℂ) (hz : z ∈ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ G))
      (t : T) (ht : t ∈ U) (heq : N.chart i t = z ∘ l) : M.chart j (f t) = z ∘ r := by
    funext k
    let p := MvPolynomial.X (r k) * rename l (D k) - rename l (P k)
    have hv (v : Fin m ⊕ Fin n → ℂ) : eval v p = 0 ↔
        v (r k) * eval (v ∘ l) (D k) = eval (v ∘ l) (P k) := by
      simp only [p, map_sub, map_mul, eval_X, eval_rename, sub_eq_zero]
    have hp : p ∈ MvPolynomial.vanishingIdeal ℂ G := by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨hD, hP⟩ := (hr u hu.2).2.2 k
      exact (hv _).mpr ((eq_div_iff hD).mp hP)
    have h := (hv _).mp (hz p hp)
    rw [← heq] at h
    obtain ⟨hD, hP⟩ := (hr t ht).2.2 k
    exact hP.trans ((eq_div_iff hD).mpr h).symm
  let q := fun v => L v ∘ l
  have hq : AnalyticAt ℂ q (M.chart j (f y)) :=
    analyticAt_pi_iff.mpr fun k => analyticAt_pi_iff.mp hL (l k)
  have hq₀ : q (M.chart j (f y)) = N.chart i y := congrArg (· ∘ l) h₀
  have hqt : Tendsto q (𝓝 (M.chart j (f y))) (𝓝 (N.chart i y)) :=
    hq₀ ▸ hq.continuousAt.tendsto
  obtain ⟨W, hW, hu⟩ := (N.near_of_isOpen ho hy.2).in_chart hi
  have hnear := he.and (hqt.eventually ((N.eventually_affinePiece i Y hY hi).and hW))
  refine ⟨i, j, q, hi, hj, hq, hq₀, j, hj, _, hnear, fun b hbj hh hb => ?_⟩
  obtain ⟨hL, hLb⟩ := hh.1 (htarg b hb hbj)
  obtain ⟨t, ht, hti, hte⟩ := hh.2.1 (hsrc _ hL)
  have htU := hu t hti (hte.symm ▸ hh.2.2)
  exact ⟨hbj, t, ht, hti, hte,
    eq_of_chart_eq (hr t htU).2.1 hbj ((hgraph _ hL t htU hte).trans hLb)⟩

theorem RegularInCharts.exists_chart_section (hf : N.RegularInCharts M f) (Y : Subvariety T) :
    ∃ y ∈ (Y : Set T), ∃ (i : Fin m) (j : Fin n) (q : Vec n → Vec m),
      N.rep y i ≠ 0 ∧ M.rep (f y) j ≠ 0 ∧ AnalyticAt ℂ q (M.chart j (f y)) ∧
      q (M.chart j (f y)) = N.chart i y ∧
      M.Near (f y) (fun b => b ∈ (hf.imageClosure Y : Set X) → M.rep b j ≠ 0 ∧
        ∃ a ∈ (Y : Set T), N.rep a i ≠ 0 ∧ N.chart i a = q (M.chart j b) ∧ f a = b) := by
  obtain ⟨E, _, hn, he⟩ := hf.generic_chart_section Y
  obtain ⟨y, hy, hy'⟩ := Set.not_subset.mp hn
  exact ⟨y, hy, he y hy hy'⟩

theorem RegularInCharts.exists_near_image (hf : N.RegularInCharts M f) (Y : Subvariety T) :
    ∃ x ∈ (hf.imageClosure Y : Set X),
      M.Near x (fun z => z ∈ (hf.imageClosure Y : Set X) → z ∈ f '' (Y : Set T)) := by
  obtain ⟨y, hy, _, _, _, _, _, _, _, hn⟩ := hf.exists_chart_section Y
  refine ⟨f y, subset_closure ⟨y, hy, rfl⟩, hn.mono fun z h hz => ?_⟩
  obtain ⟨_, u, hu, _, _, he⟩ := h hz
  exact ⟨u, hu, he⟩

end ZilberPink.Coordinates.ProjectiveModel
