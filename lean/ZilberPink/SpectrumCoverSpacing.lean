import ZilberPink.SpectrumCoverUnit
import ZilberPink.SpectrumCoverIndependent

/-!
# Reducing to geometrically separated punctures

At each cardinality of the puncture set an arbitrary positive
upper bound on the ratio of successive positive punctures can
be imposed. The ranks of the direct images are unrestricted.
-/

namespace ZilberPink.ScottMotion

open Set Function Coordinates PathCover Fuchsian AffineLine
open Fuchsian.Infinitesimal.Equations.Filtered
noncomputable section

variable {P Q : Finset ℂ}

namespace RealSites
open Filter TubeModel
open scoped Topology

def Spaced (ε : ℝ) (P : Finset ℂ) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, x.re < y.re → x.re < ε * y.re

theorem pow_re {x : ℂ} (hx : x.im = 0) (n : ℕ) : (x^n).re = x.re^n := by
  have h : x = (x.re:ℂ) := Complex.ext rfl hx
  rw [h,←Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_re]

theorem InUnit.raised (h : InUnit P) {n : ℕ} (hn : 0 < n) : InUnit (raised P n) := by
  refine ⟨h.1.raised hn,fun _ ht => ?_⟩
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ht
  rw [pow_re (h.1.2.2.1 z hz)]
  exact ⟨pow_nonneg (h.2 z hz).1 _,pow_le_one₀ (h.2 z hz).1 (h.2 z hz).2⟩

theorem InUnit.eventually_spaced (h : InUnit P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Spaced ε (RealSites.raised P n) := by
  have he (x : ℂ) (hx : x ∈ P) (y : ℂ) (hy : y ∈ P) :
      ∀ᶠ n : ℕ in atTop, (x^n).re < (y^n).re → (x^n).re < ε * (y^n).re := by
    simp only [pow_re (h.1.2.2.1 _ hx),pow_re (h.1.2.2.1 _ hy)]
    by_cases ht : x.re < y.re
    · have hp := lt_of_le_of_lt (h.2 x hx).1 ht
      have hv := tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg (h.2 x hx).1 hp.le) ((div_lt_one hp).mpr ht)
      filter_upwards [hv.eventually_lt_const hε] with n hn _
      rw [div_pow] at hn
      exact (div_lt_iff₀ (pow_pos hp n)).mp hn
    exact Eventually.of_forall fun n hn => (ht (lt_of_pow_lt_pow_left₀ n (h.2 y hy).1 hn)).elim
  filter_upwards [(eventually_all_finset P).mpr fun x hx => (eventually_all_finset P).mpr (he x hx)] with n hn
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
  exact hn a ha b hb

theorem InUnit.enlarge (h : InUnit P) (l : ℕ) :
    ∃ Q : Finset ℂ, P ⊆ Q ∧ InUnit Q ∧ ¬ RankBound Q l := by
  obtain ⟨v,hv,ht⟩ := exists_independent zero_lt_one (l+1)
  let T := P ∪ Finset.univ.image v
  have hp : P ⊆ T := Finset.subset_union_left
  have hu (i) : v i ∈ T := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  refine ⟨T,hp,⟨⟨hp h.1.1,hp h.1.2.1,?_,?_⟩,?_⟩,fun H => H _ hu hv⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with ha|ha
    · exact h.1.2.2.1 z ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact (ht i).1
  · intro z hz hc
    rcases Finset.mem_union.mp hz with ha|ha
    · exact h.1.2.2.2 z ha hc
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact (hv.transcendental i hc).elim
  intro z hz
  rcases Finset.mem_union.mp hz with ha|ha
  · exact h.2 z ha
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  exact Ioo_subset_Icc_self (ht i).2

def Targets (l : ℕ) (ε : ℕ → ℝ) (P : Finset ℂ) : Prop :=
  InUnit P ∧ ¬ RankBound P l ∧ Spaced (ε P.card) P

theorem of_targets {l : ℕ} {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (h : ∀ P, Targets l ε P → OmissionTest P) (P : Finset ℂ) : OmissionTest P := by
  apply of_unit _ P
  intro T hT
  obtain ⟨Q,hs,hQ,hb⟩ := hT.enlarge l
  have hu : ∀ᶠ n : ℕ in atTop, ∀ m ∈ Finset.range (Q.card+1), Spaced (ε m) (raised Q n) :=
    (eventually_all_finset _).mpr (fun m _ => hQ.eventually_spaced (hε m))
  obtain ⟨n,hn,ht⟩ := ((eventually_gt_atTop 0).and hu).exists
  apply OmissionTest.restrict (Q:=Q) _ hs
  apply of_raised hQ.1 hn
  refine h _ ⟨hQ.raised hn,?_,ht _ (Finset.mem_range.mpr (Nat.lt_succ_of_le Finset.card_image_le))⟩
  intro hh
  apply hb
  intro a ha hi
  exact hh _ (fun i => Finset.mem_image_of_mem _ (ha i)) (independent_power hi hn)

end RealSites
end
end ZilberPink.ScottMotion
