import ZilberPink.OrbitLineDensity
import ZilberPink.RegularGerm
import ZilberPink.GenericFilter

/-!
# Arithmetic equations of a local complex chart
-/

namespace ZilberPink.SheetReturns

open Coordinates Set Filter Separation Precision.DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q : ℕ} {π : Fin n → Fin q} {b : ℕ}
open MvPolynomial

namespace ArithmeticPiece
variable (E : CoeffField) (S : Set (Vec q)) (x : Vec q)

def localIdeal : Ideal (Affine.Poly E q) where
  carrier := {p | ∀ᶠ v in 𝓝[S] x, eval₂ (algebraMap E ℂ) v p = 0}
  zero_mem' := by
    change ∀ᶠ v in 𝓝[S] x, eval₂ (algebraMap E ℂ) v 0 = 0
    exact .of_forall fun _ => eval₂_zero ..
  add_mem' := by
    intro f g hf hg
    change ∀ᶠ v in 𝓝[S] x, eval₂ (algebraMap E ℂ) v (f+g) = 0
    filter_upwards [hf,hg] with v h₁ h₂
    rw [eval₂_add,h₁,h₂,add_zero]
  smul_mem' f g hg := by
    change ∀ᶠ v in 𝓝[S] x, eval₂ (algebraMap E ℂ) v (f*g) = 0
    filter_upwards [hg] with v h
    rw [eval₂_mul,h,mul_zero]

theorem localIdeal_near : ∀ᶠ v in 𝓝[S] x, ∀ p ∈ localIdeal E S x, eval₂ (algebraMap E ℂ) v p = 0 := by
  obtain ⟨t,ht⟩ := IsNoetherian.noetherian (localIdeal E S x)
  have h : ∀ᶠ v in 𝓝[S] x, ∀ p ∈ t, eval₂ (algebraMap E ℂ) v p = 0 :=
    (eventually_all_finset t).mpr (fun p hp => (show p ∈ localIdeal E S x from ht ▸ Submodule.subset_span hp))
  filter_upwards [h] with v hv
  change localIdeal E S x ≤ RingHom.ker (eval₂Hom (algebraMap E ℂ) v)
  rw [← ht]
  exact Submodule.span_le.mpr hv

variable {S x}

theorem localIdeal_self (hx : x ∈ S) {p : Affine.Poly E q} (hp : p ∈ localIdeal E S x) :
    eval₂ (algebraMap E ℂ) x p = 0 := by
  have h : ∀ᶠ v in 𝓝 x, v ∈ S → eval₂ (algebraMap E ℂ) v p = 0 := eventually_nhdsWithin_iff.mp hp
  exact h.self_of_nhds hx

theorem prime_of_regular {d : ℕ} (h : ComplexGerms.RegularAt S x d) : (localIdeal E S x).IsPrime := by
  obtain ⟨f,g,hf,hg,rfl,he,hi⟩ := h
  have ht : Tendsto f (𝓝 0) (𝓝[S] (f 0)) := tendsto_nhdsWithin_iff.mpr
    ⟨hf.continuousAt,he.mono fun _ h => h.1⟩
  have hx : f 0 ∈ S := he.self_of_nhds.1
  have hu : Tendsto g (𝓝[S] (f 0)) (𝓝 0) := by
    have hg' : Tendsto g (𝓝[S] (f 0)) (𝓝 (g (f 0))) := hg.continuousAt.continuousWithinAt
    rwa [he.self_of_nhds.2] at hg'
  let H := fun (p : Affine.Poly E q) t => eval₂ (algebraMap E ℂ) (f t) p
  have ha (p) : AnalyticAt ℂ (H p) 0 := by
    simp only [H,← eval_map]
    exact AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp hf) _
  have avoid (p) (hp : p ∉ localIdeal E S (f 0)) : ∀ᶠ t in ComplexGerms.generic (0 : Vec d), H p t ≠ 0 := by
    refine ⟨_,ha p,not_eventually.mp ?_,.of_forall fun _ h => h⟩
    intro h
    apply hp
    filter_upwards [hu.eventually h,hi.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hy' hy''
    simpa only [H,hy' hy''] using hy
  constructor
  · intro h
    have h₁ : 1 ∈ localIdeal E S (f 0) := by rw [h]; trivial
    simpa using localIdeal_self E hx h₁
  intro p r h
  by_contra! hn
  have hh : ∀ᶠ t in 𝓝 0, H (p*r) t = 0 := ht.eventually h
  obtain ⟨t,hp,hr,hh⟩ := ((avoid p hn.1).and ((avoid r hn.2).and (hh.filter_mono ComplexGerms.generic_le_nhds))).exists
  exact mul_ne_zero hp hr (by simpa only [H,eval₂_mul] using hh)

end ArithmeticPiece
end
end ZilberPink.SheetReturns
