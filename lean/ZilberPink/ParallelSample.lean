import ZilberPink.ParallelMove
import ZilberPink.ParallelPrimes

/-!
# Sampling a low algebraic mark on an admissible parallel slice
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CoverProjection

open Set Filter PrimeChart PathCover Function Topology
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {F : M.CoverProjection (d+1)} {A : ParallelSlices F.p} (D : F.ParallelField A)
open MvPolynomial PrimeChart.ArithmeticProjection Separation
open RiemannCover GaloisPacket LevelReturn Module
namespace ParallelField

open Precision Locus RealSampling Metric
variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {z : ℕ → Vec (n+1)} {Q : ℕ → Finset (JetRing ((n+1)+(n+1)))}

include D in
theorem exists_parallel_sample (hu : Tendsto u (I : Filter ℕ) atTop)
    (hQ : LowHeightList I u Q) (hz : ∀ᶠ a in (I : Filter ℕ), z a ∈ range (F.position A) ∩ Locus.positive (Q a)) :
    ∃ b : ℕ → Vec (n+1), Small I u b ∧
      ∀ᶠ a in (I : Filter ℕ), JoinedIn (range (F.position A) ∩ Locus.positive (Q a)) (z a) (b a) ∧
        F.offsetMap A (b a) ∈ A.offsets := by
  classical
  obtain ⟨p,hp,hn,he⟩ := A.arithmetic_offsets
  let U := fun a => range (F.position A) ∩ Locus.positive (Q a)
  have h (a) : ∃ w, z a ∈ U a → JoinedIn (U a) (z a) w ∧ eval (F.offsetMap A w) p ≠ 0 := by
    by_cases h : z a ∈ U a
    · obtain ⟨w,hw⟩ := F.joined_offset A (isOpen_positive _) h hn
      exact ⟨w,fun _ => hw⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose w hw using h
  have hw' := hz.mono fun a h => hw a h
  let f := bind₁ (fun i : Fin d => F.shift A i.succ) p
  have hf (v : Vec (n+1)) : eval v f = eval (F.offsetMap A v) p := eval₂Hom_bind₁ (RingHom.id ℂ) v _ _
  have hl : LowHeight I u (fun _ => f * F.pole) :=
    (lowHeight_const hu (Chow.algebraic_bind₁ hp (fun i e => D.algebraic_of_mem (D.shift i.succ e)))).mul
      (lowHeight_const hu (fun e => D.algebraic_of_mem (D.pole e))) hu
  let Q' := fun a => insert (normTest (f * F.pole)) (Q a)
  have hQ' : LowHeightList I u Q' := low_insert hu (low_normTest hu hl) hQ
  have hw'' : ∀ᶠ a in (I : Filter ℕ), w a ∈ Locus.positive (Q' a) := by
    filter_upwards [hw'] with a hw t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · rw [normTest_eval,sq_pos_iff,norm_ne_zero_iff,map_mul,hf]
      exact mul_ne_zero hw.2 ((D.equations _).mp hw.1.target_mem.1).1
    exact hw.1.target_mem.2 _ ht
  obtain ⟨N⟩ := exists_maximalSystem hu w
  obtain ⟨b,hb,hh⟩ := N.exists_reachable_sample hu hQ' hw''
  have hd := D.prime_position N hu (hw'.mono fun _ h => h.1.target_mem.1)
  obtain ⟨_,_,ha⟩ := (D.offset_polynomial hu).small hu hb
  refine ⟨b,hb,?_⟩
  filter_upwards [hw',hh,hd,ha] with a hw hh hd ha
  have hr (v) (hv : v ∈ N.region a (Q' a)) : eval (F.offsetMap A v) p ≠ 0 ∧ eval v F.pole ≠ 0 := by
    have h := hv.1.1 _ (Finset.mem_insert_self ..)
    rwa [normTest_eval,sq_pos_iff,norm_ne_zero_iff,map_mul,hf,mul_ne_zero_iff] at h
  have hs : N.region a (Q' a) ⊆ U a := fun v hv =>
    ⟨hd _ hv.2 (hr v hv).2,fun t ht => hv.1.1 _ (Finset.mem_insert_of_mem ht)⟩
  obtain ⟨J,hJ,_,hj,_⟩ := ha
  letI := hJ
  exact ⟨hw.1.trans (hh.mono hs),he _ (fun i =>
    (Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) (⟨_,hj i⟩ : J)).algHom J.val) (hr _ hh.target_mem).1⟩

end ParallelField
end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection
