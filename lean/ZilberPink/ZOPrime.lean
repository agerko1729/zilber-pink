import ZilberPink.ZLEquations
import ZilberPink.AffineDensity
import ZilberPink.GenericFilter

/-!
# The prime of an implicit algebraic germ

It gives the unique irreducible component of the selected
equations through the center, and the displayed Jacobian
kernel is its full Zariski tangent space.
-/

namespace ZilberPink.Precision.Locus.Chart

open Filter MvPolynomial Coordinates Separation PrimeChart
open scoped Topology
noncomputable section

variable {n : ℕ} {s : Finset (Fin n)} {p : PolyField n} {x : Vec n} (C : Chart s p x)

def germIdeal : Ideal (JetRing n) where
  carrier := {f | ∀ᶠ u in 𝓝 0, eval (C.c u) f = 0}
  zero_mem' := .of_forall fun _ => map_zero _
  add_mem' hf hg := (hf.and hg).mono fun _ h => by rw [map_add,h.1,h.2,add_zero]
  smul_mem' f g hg := hg.mono fun _ h => by rw [smul_eq_mul,map_mul,h,mul_zero]

theorem center_zero {f : JetRing n} (hf : f ∈ C.germIdeal) : eval x f = 0 := by
  rw [← C.center]
  exact (show ∀ᶠ u in 𝓝 0, eval (C.c u) f = 0 from hf).self_of_nhds

private theorem isPrime_germIdeal : C.germIdeal.IsPrime := by
  constructor
  · intro h
    have h₁ : 1 ∈ C.germIdeal := by rw [h]; trivial
    exact one_ne_zero ((map_one _).symm.trans (C.center_zero h₁))
  intro f g h
  let G := ComplexGerms.generic (0 : Vec (dimension s))
  have avoid (q) (hq : q ∉ C.germIdeal) : ∀ᶠ t in G, eval (C.c t) q ≠ 0 :=
    ⟨_,AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp C.analytic) q,not_eventually.mp hq,
      .of_forall fun _ h => h⟩
  by_contra! hn
  have hh : ∀ᶠ t in 𝓝 0, eval (C.c t) (f*g) = 0 := h
  obtain ⟨_,hf,hg,h'⟩ := ((avoid f hn.1).and ((avoid g hn.2).and (hh.filter_mono ComplexGerms.generic_le_nhds))).exists
  exact mul_ne_zero hf hg ((map_mul _ _ _).symm.trans h')

def prime : Spec n := ⟨C.germIdeal,C.isPrime_germIdeal⟩

theorem center_mem : x ∈ PrimeChart.locus C.prime := fun _ h => C.center_zero h

theorem mem_prime (q : JetRing n) :
    q ∈ C.prime.asIdeal ↔ ∀ᶠ y in 𝓝 x, values p y - values p x ∈ free s → eval y q = 0 := by
  change (∀ᶠ t in 𝓝 0, eval (C.c t) q = 0) ↔ _
  constructor
  · intro h
    have ht : Tendsto C.q (𝓝 x) (𝓝 0) := C.zero ▸ C.back.continuousAt.tendsto
    filter_upwards [ht.eventually h,C.recovers] with y hy heq ht
    rwa [heq ht] at hy
  intro h
  have ht : Tendsto C.c (𝓝 0) (𝓝 x) := by simpa only [C.center] using C.analytic.continuousAt.tendsto
  filter_upwards [ht.eventually h,C.equation] with t ht heq
  apply ht
  rw [heq,add_sub_cancel_left]
  exact (range_directions _ _).mp ⟨t,rfl⟩

variable (hz : ∀ i ∈ s, eval x (p i) = 0)
include hz

theorem row_mem {i} (hi : i ∈ s) : p i ∈ C.prime.asIdeal :=
  (C.mem_prime _).mpr (.of_forall fun _ h => (sub_eq_zero.mp (h i hi)).trans (hz i hi))

theorem prime_le {P : Spec n} (hx : x ∈ PrimeChart.locus P) (he : ∀ i ∈ s, p i ∈ P.asIdeal) : C.prime ≤ P := by
  intro q hq
  by_contra hn
  obtain ⟨y,⟨hy,hne⟩,hh⟩ :=
    ((frequently_mem_locus_ne P hx hn).and_eventually ((C.mem_prime q).mp hq)).exists
  exact hne (hh (fun i hi => sub_eq_zero.mpr ((hy _ (he i hi)).trans (hz i hi).symm)))

theorem locus_iff :
    ∀ᶠ y in 𝓝 x, y ∈ PrimeChart.locus C.prime ↔ ∀ i ∈ s, eval y (p i) = 0 := by
  obtain ⟨E,hE⟩ := IsNoetherian.noetherian C.prime.asIdeal
  have hh (q) (hq : q ∈ E) := (C.mem_prime q).mp (hE ▸ Submodule.subset_span hq)
  filter_upwards [(eventually_all_finset E).mpr hh] with y hy
  refine ⟨fun hm i hi => hm _ (C.row_mem hz hi),fun hm => ?_⟩
  have he : C.prime.asIdeal ≤ RingHom.ker (eval y) := by
    rw [← hE,Submodule.span_le]
    exact fun q hq => hy q hq (fun i hi => sub_eq_zero.mpr ((hm i hi).trans (hz i hi).symm))
  exact he

theorem tangent_iff (v : Vec n) :
    (atPoint p x).mulVec v ∈ free s ↔
      ∀ q ∈ C.prime.asIdeal, fderiv ℂ (fun z => eval z q) x v = 0 := by
  constructor
  · intro hv q hq
    obtain ⟨w,rfl⟩ := (C.tangent v).mpr hv
    let f := fun z : Vec n => eval z q
    have hf : AnalyticAt ℂ f (C.c 0) := AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) q
    have he : f ∘ C.c =ᶠ[𝓝 0] fun _ => 0 := hq
    have ht := he.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_comp _ hf.differentiableAt C.analytic.differentiableAt,C.center,fderiv_const_apply] at ht
    exact DFunLike.congr_fun ht w
  intro hv i hi
  exact (differential _ _ _).symm.trans (hv _ (C.row_mem hz hi))

end
end ZilberPink.Precision.Locus.Chart
