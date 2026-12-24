import ZilberPink.AffinePointPolynomial
import ZilberPink.AlgebraicLocalProjective
import ZilberPink.CommonPole.Rank
import ZilberPink.PeriodBounds.Graphs
import ZilberPink.PointBounds.FlagRank
import ZilberPink.SPDimension
import ZilberPink.UFImageDimension

/-!
# Algebraic dimension from coordinate relations on a dense sample

On an affine irreducible locus, as many coordinates as its dimension
vary independently on a complex open ball. No nonzero polynomial
supported on those coordinates can vanish on a Zariski-dense sample.
-/

namespace ZilberPink.Coordinates.HorizontalDimension

open Filter Function MvPolynomial Set
open scoped Topology
noncomputable section

variable {n d b : ℕ}

private abbrev affine (n : ℕ) := AffinePrincipal.obj (PeriodAffine.unit n) one_ne_zero

private def value (y : (affine n).X) : Vec n := PeriodAffine.coords ((PeriodAffine.model n).point y)

private theorem free_coordinates (Z : Subvariety (affine n).X) :
    ∃ (e : ℕ) (k : Fin e → Fin n) (w : Vec e), sdim Z ≤ e ∧ Injective k ∧
      ∀ᶠ t in 𝓝 0, ∃ y ∈ (Z : Set (affine n).X), value y ∘ k = w + t := by
  let M := PeriodAffine.model n
  have h : ∃ x ∈ (Z : Set (affine n).X), M.rep x 0 ≠ 0 :=
    Z.isIrreducible.1.imp fun x hx => ⟨hx, AffinePrincipal.nonzero _ x⟩
  obtain ⟨e, q, hb, hq, hc⟩ := PrimeChart.exists_chart_coheight (M.chartPrime 0 Z h)
  rw [M.coheight_chartPrime_eq_height 0 Z h] at hb
  have hd : sdim Z ≤ e := Int.ofNat_le.mpr (ENat.toNat_le_of_le_coe hb)
  have hex : ∃ x ∈ (Z : Set (affine n).X), eval (M.chart 0 x) q ≠ 0 := by
    by_contra! he
    exact hq ((M.mem_chartPrime 0 Z h q).mpr fun x hx _ => he x hx)
  obtain ⟨x, hx, hqx⟩ := hex
  have hx' := AffinePrincipal.nonzero (PeriodAffine.unit n) x
  obtain ⟨c⟩ := hc _ (M.affinePiece_subset 0 Z h ⟨x, hx, hx', rfl⟩) hqx
  have ht : Tendsto c.g (𝓝 0) (𝓝 (M.chart 0 x)) := by
    simpa only [c.center] using c.analytic.continuousAt.tendsto
  have hh : ∀ᶠ t in 𝓝 0, ∃ y ∈ (Z : Set (affine n).X),
      M.chart 0 y ∘ c.idx = M.chart 0 x ∘ c.idx + t := by
    filter_upwards [c.coords, c.lands, ht.eventually (M.eventually_affinePiece 0 Z h hx')] with t he hl hy
    obtain ⟨y, hy, _, hv⟩ := hy hl
    exact ⟨y, hy, by rw [hv, he]⟩
  have hv (y : (affine n).X) : M.chart 0 y = Fin.cons 1 (value y) :=
    PeriodAffine.target_chart (M.point y)
  have hf (i : Fin e) : ∃ y, M.chart 0 y (c.idx i) ≠ M.chart 0 x (c.idx i) ∧
      ∀ j ≠ i, M.chart 0 y (c.idx j) = M.chart 0 x (c.idx j) := by
    let u := (Pi.single i 1 : Vec e)
    have ht' : Tendsto (fun z : ℂ => z • u) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_id.smul continuous_const).tendsto (0:ℂ) :
        Tendsto (fun z : ℂ => z • u) (𝓝 0) (𝓝 ((0:ℂ) • u)))
    obtain ⟨z, hz, y, _, hy⟩ := (eventually_mem_nhdsWithin.and
      ((ht'.mono_left (nhdsWithin_le_nhds (s:={(0:ℂ)}ᶜ))).eventually hh)).exists
    change z ≠ 0 at hz
    refine ⟨y, ?_, fun j hj => ?_⟩
    · have hi := congrFun hy i
      simp [u] at hi
      rw [hi]
      simp [hz]
    simpa [u, hj] using congrFun hy j
  have hn (i : Fin e) : c.idx i ≠ 0 := by
    obtain ⟨y, hy, _⟩ := hf i
    intro he
    simp [he, hv] at hy
  choose k hk using fun i => Fin.exists_succ_eq_of_ne_zero (hn i)
  have hi : Injective k := by
    intro i j he
    by_contra hn
    obtain ⟨y, hy, hg⟩ := hf i
    rw [← hk i, he, hk j] at hy
    exact hy (hg j (Ne.symm hn))
  refine ⟨e, k, value x ∘ k, hd, hi, ?_⟩
  filter_upwards [hh] with t ht
  obtain ⟨y, hy, he⟩ := ht
  refine ⟨y, hy, funext fun i => ?_⟩
  simpa only [comp_apply, Pi.add_apply, hv, ← hk i, Fin.cons_succ] using congrFun he i

variable {B C : ModelObj} {f : B.X → Vec n} {Y : Subvariety B.X} {U : Set B.X}

theorem sdim_of_dependent (hf : ∀ i, Scalar B (fun x => f x i))
    (hU : closure U = (Y : Set B.X))
    (h : ∀ J : Finset (Fin n), d < J.card → IncidenceCount.Dependent (fun x : U => f x) b J) :
    sdim ((PeriodAffine.regular_tuple hf).imageClosure Y) ≤ d := by
  classical
  let H := PeriodAffine.regular_tuple hf
  let Z : Subvariety (affine n).X := H.imageClosure Y
  obtain ⟨e, k, w, he, hk, hw⟩ := free_coordinates Z
  suffices e ≤ d from he.trans (Int.ofNat_le.mpr this)
  by_contra! hn
  let J := Finset.univ.image k
  have hJ : J.card = e := by simp [J, Finset.card_image_of_injective _ hk]
  obtain ⟨p, hp, _, hvars, hval⟩ := h J (by rwa [hJ])
  let E := {y : (affine n).X | eval (value y) p = 0}
  have hE : IsClosed E := PeriodAffine.isClosed_preimage (A:={z | eval z p = 0})
    (G:={p}) (by simp)
  have hz : (Z : Set (affine n).X) ⊆ E := by
    apply closure_minimal _ hE
    rw [← hU]
    apply image_subset_iff.mpr
    apply closure_minimal _ (hE.preimage H.continuous)
    intro x hx
    change eval (value (PeriodAffine.into (f x))) p = 0
    simpa only [value, PeriodAffine.coords_into] using hval ⟨x, hx⟩
  have hsub : ↑p.vars ⊆ Set.range k := fun i hi => by
    obtain ⟨j, _, he⟩ := Finset.mem_image.mp (hvars hi)
    exact ⟨j, he⟩
  obtain ⟨q, hq⟩ := exists_rename_eq_of_vars_subset_range p k hk hsub
  have hh : ∀ᶠ t in 𝓝 0, eval (w + t) q = 0 := by
    filter_upwards [hw] with t ht
    obtain ⟨y, hy, he⟩ := ht
    rw [← he, ← eval_rename, hq]
    exact hz hy
  have ha : AnalyticOnNhd ℂ (fun t : Vec e => eval (w+t) q) univ :=
    fun t _ => AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp (analyticAt_const.add analyticAt_id)) q
  have hall := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ 0) hh
  have hzero : q = 0 := MvPolynomial.funext fun y => by simpa using hall (mem_univ (y-w))
  exact hp (by rw [← hq, hzero, map_zero])

theorem sdim_le_add_of_dependent {π : B.X → C.X}
    (hπ : B.M.RegularInCharts C.M π) (hf : ∀ i, Scalar B (fun x => f x i))
    (hi : InjOn (fun x => (π x, f x)) (Y : Set B.X)) (hU : closure U = (Y : Set B.X))
    (h : ∀ J : Finset (Fin n), d < J.card → IncidenceCount.Dependent (fun x : U => f x) b J) :
    sdim Y ≤ sdim (hπ.imageClosure Y) + d := by
  let H := PeriodAffine.regular_tuple hf
  let g : B.X → (C.product (affine n)).X := fun x => ⟨π x, PeriodAffine.into (f x)⟩
  have hg : B.M.RegularInCharts (C.product (affine n)).M g := hπ.segreMk H
  have hgi : InjOn g (Y : Set B.X) := by
    intro x hx y hy he
    apply hi hx hy
    have hh := congrArg (fun z : (C.product (affine n)).X => (z.fst, value z.snd)) he
    simpa only [g, value, PeriodAffine.coords_into] using hh
  let W := C.M.productVariety (affine n).M (hπ.imageClosure Y) (H.imageClosure Y)
  have hle : hg.imageClosure Y ≤ W := by
    apply closure_minimal _ W.isClosed
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨subset_closure ⟨x, hx, rfl⟩, subset_closure ⟨x, hx, rfl⟩⟩
  have hz : sdim (hg.imageClosure Y) ≤ sdim W := Int.ofNat_le.mpr
    (ENat.toNat_le_toNat (Order.height_mono hle) ((C.product (affine n)).M.height_lt_top W).ne)
  rw [hg.sdim_imageClosure_eq_of_injOn Y hgi,
    show sdim W = _ from C.M.sdim_productVariety (affine n).M _ _] at hz
  exact hz.trans (add_le_add_right (sdim_of_dependent hf hU h) _)

end
end ZilberPink.Coordinates.HorizontalDimension

/-! ## Coordinate dependence on an algebraic locus -/

namespace ZilberPink.Coordinates.HorizontalDimension

open Function MvPolynomial Set

noncomputable section

variable {n d : ℕ} {B : ModelObj} {f : B.X → Vec n} {Y : Subvariety B.X}

/-- More than d regular coordinates on a variety of dimension at most d
satisfy a polynomial relation. The degree bound is uniform in the choice
of coordinates and sample, for the given variety and regular map. -/
theorem dependent_of_sdim_image (hf : ∀ i, Scalar B (fun x => f x i)) (hy : sdim Y ≤ d) :
    ∃ b, ∀ {I : Type} (w : I → Vec n), range w ⊆ f '' (Y : Set B.X) →
      ∀ J : Finset (Fin n), d < J.card → IncidenceCount.Dependent w b J := by
  classical
  have hp (J : Finset (Fin n)) : ∃ p : PrimeChart.Pol n,
      d < J.card → p ≠ 0 ∧ p.vars ⊆ J ∧ ∀ x ∈ (Y : Set B.X), eval (f x) p = 0 := by
    by_cases hj : d < J.card
    swap
    · exact ⟨0, fun h => (hj h).elim⟩
    let k := J.orderEmbOfFin rfl
    let g := fun x => f x ∘ k
    have hg : B.M.RegularInCharts (affine J.card).M (PeriodAffine.into ∘ g) :=
      PeriodAffine.regular_tuple (fun i => hf (k i))
    let Z := hg.imageClosure Y
    have hn : (Z : Set (affine J.card).X) ≠ univ := by
      intro he
      have he' : Z = whole (affine J.card).X := SetLike.coe_injective he
      have hd : sdim Z ≤ d := (hg.sdim_imageClosure_le Y).trans hy
      rw [he', show sdim (whole (affine J.card).X) = J.card from AffinePrincipal.dimension _ _] at hd
      omega
    obtain ⟨q,hq,hv⟩ := AffinePrincipal.exists_separator _ _ Z.isClosed hn
    refine ⟨rename k q, fun _ => ⟨fun h => hq (rename_injective k k.injective (h.trans (map_zero _).symm)),
      ?_, ?_⟩⟩
    · intro i hi
      obtain ⟨j,_,rfl⟩ := mem_vars_rename _ _ hi
      exact J.orderEmbOfFin_mem rfl j
    intro x hx
    rw [eval_rename]
    have h := hv (PeriodAffine.into (g x)) (subset_closure ⟨x,hx,rfl⟩)
    simpa only [PeriodAffine.into, AffinePrincipal.back_into] using h
  choose p hp using hp
  refine ⟨Finset.univ.sup (fun J => (p J).totalDegree), fun w hw J hJ => ?_⟩
  obtain ⟨hn,hv,he⟩ := hp J hJ
  refine ⟨p J, hn, Finset.le_sup (f := fun J => (p J).totalDegree) (Finset.mem_univ J), hv, fun i => ?_⟩
  obtain ⟨x,hx,he'⟩ := hw (mem_range_self i)
  rw [← he']
  exact he x hx

theorem dependent_of_sdim {Y : Subvariety (AffinePrincipal.obj (PeriodAffine.unit n) one_ne_zero).X}
    (hy : sdim Y ≤ d) :
    ∃ b, ∀ {I : Type} (w : I → Vec n),
      (∀ i, PeriodAffine.into (w i) ∈ (Y : Set (AffinePrincipal.obj (PeriodAffine.unit n) one_ne_zero).X)) →
      ∀ J : Finset (Fin n), d < J.card → IncidenceCount.Dependent w b J := by
  have hf : ∀ i, Scalar (affine n) (fun x => value x i) :=
    AffinePrincipal.sliceCoord_regular (PeriodAffine.unit n) one_ne_zero
  obtain ⟨b, hb⟩ := dependent_of_sdim_image hf hy
  refine ⟨b, fun w hw => hb w ?_⟩
  rintro _ ⟨i,rfl⟩
  exact ⟨PeriodAffine.into (w i), hw i, PeriodAffine.coords_into _⟩

end
end ZilberPink.Coordinates.HorizontalDimension

/-!
## Polynomial relations on the flag coordinates of a sample
-/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set MvPolynomial IncidenceCount
noncomputable section

variable {I : Type} {h a b d p : ℕ}

private theorem drop_parameters {x : I → Vec a} {w : I → Vec h}
    (hr : ∀ J : Finset (Fin (h+a)), d < J.card →
      Dependent (fun i => Fin.append (w i) (x i)) b J) :
    ∃ b', ∀ J : Finset (Fin a), d < J.card → Dependent x b' J := by
  classical
  have hex (J : Finset (Fin a)) : ∃ n, d < J.card → Dependent x n J := by
    by_cases hj : d < J.card
    swap
    · exact ⟨0, fun ht => (hj ht).elim⟩
    let i : Fin a → Fin (h+a) := Fin.natAdd h
    have hi : Function.Injective i := Fin.natAdd_injective _ _
    obtain ⟨q,hq,_,hv,he⟩ := hr (J.image i) (by rwa [Finset.card_image_of_injective _ hi])
    let j : J → Fin a := Subtype.val
    have hu : (q.vars : Set _) ⊆ Set.range (i ∘ j) := by
      intro t ht
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp (hv ht)
      exact ⟨⟨k,hk⟩,rfl⟩
    obtain ⟨Q,rfl⟩ := exists_rename_eq_of_vars_subset_range q (i ∘ j) (hi.comp Subtype.val_injective) hu
    refine ⟨(rename j Q).totalDegree,fun _ => ⟨rename j Q, ?_, le_rfl, ?_, fun t => ?_⟩⟩
    · intro h
      apply hq
      rw [← rename_rename, h, map_zero]
    · intro k hk
      obtain ⟨v,_,rfl⟩ := mem_vars_rename _ _ hk
      exact v.property
    simpa only [eval_rename, Function.comp_def, i, Fin.append_right] using he t
  choose n hn using hex
  refine ⟨∑ J, n J, fun J hJ => ?_⟩
  obtain ⟨q,hq,hd,hv,he⟩ := hn J hJ
  exact ⟨q,hq,hd.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ J)),hv,he⟩

/-- Bounded witness dimension and bounded relative flag rank imply polynomial
dependence of the flag coordinates on the same sample. -/
theorem family_dependence (F : IncidenceCount.Family h a p) {w : I → Vec h} {x : I → Vec a}
    (hr : ∀ J : Finset (Fin h), d < J.card → Dependent w b J)
    (hi : ∀ i, Fin.append (w i) (x i) ∈ F.locus) :
    ∃ n, ∀ J : Finset (Fin a), d+p < J.card → Dependent x n J := by
  obtain ⟨D,hD⟩ := F.joint_degree b
  exact drop_parameters (hD I w x d hi hr)

end
end ZilberPink.Coordinates.HorizontalDimension
