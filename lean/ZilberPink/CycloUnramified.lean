import ZilberPink.CycloEliminate
import ZilberPink.CycloPull

/-!
# Irreducible pullbacks through an unramified parameter

The powers of the new parameter collapse to
one preimage at zero. Eliminate that parameter
from each factor and propagate on the original
irreducible plane equation.
-/

namespace ZilberPink.CycloSpecialization

open Polynomial
noncomputable section
open scoped NumberField

variable {E : CoeffField} {F H : Polynomial (Polynomial E)} {Q R : Polynomial E}

structure Correspondence (F H : Polynomial (Polynomial E)) (Q R : Polynomial E) : Prop where
  source : F.Monic
  positive : 0 < F.natDegree
  irreducible : Irreducible F
  denom : R ≠ 0
  target : H.Monic
  degree : 0 < H.natDegree
  simple : (atValue H 0).Separable
  image : ∀ (x y t : ℂ), R.eval₂ (algebraMap E ℂ) x * t = Q.eval₂ (algebraMap E ℂ) x →
    (atValue F x).eval y = 0 → (atValue H t).eval y = 0
  zero : ∀ y, (atValue H 0).eval y = 0 → ∃ x, R.eval₂ (algebraMap E ℂ) x ≠ 0 ∧
    Q.eval₂ (algebraMap E ℂ) x = 0 ∧ (atValue F x).eval y = 0

private theorem degree_of_root_subset {f g : Polynomial ℂ} (hf : f.Monic) (hg : g.Monic)
    (hs : f.Separable) (h : ∀ y, f.eval y = 0 → g.eval y = 0) : f.natDegree ≤ g.natDegree := by
  rw [(IsAlgClosed.splits f).natDegree_eq_card_roots,(IsAlgClosed.splits g).natDegree_eq_card_roots]
  apply Multiset.card_le_card ((Multiset.le_iff_subset (nodup_roots hs)).mpr ?_)
  intro y hy
  exact (mem_roots hg.ne_zero).mpr (h y ((mem_roots hf.ne_zero).mp hy))

variable (h : Correspondence F H Q R) {k : ℕ} (hk : 0 < k)
include h hk

private theorem degree_of_elimination {G : Polynomial (Polynomial E)} (hg : G.Monic)
    (he : F ∣ eliminate Q R k G) : H.natDegree ≤ G.natDegree := by
  have hh : (atValue H 0).natDegree ≤ (atValue G 0).natDegree := by
    apply degree_of_root_subset (h.target.map _) (hg.map _) h.simple
    intro y hy
    obtain ⟨x,hr,hq,hf⟩ := h.zero y hy
    obtain ⟨t,ht,hy⟩ := (eliminate_iff Q R hk G hr).mp (root_of_dvd he hf)
    have ht' : t^k = 0 := (mul_eq_zero.mp (ht.trans hq)).resolve_left hr
    have hn : t = 0 := by by_contra hn; exact pow_ne_zero _ hn ht'
    rwa [hn] at hy
  simpa only [atValue,h.target.natDegree_map,hg.natDegree_map] using hh

theorem Correspondence.power : Irreducible (pull H k) := by
  have hm : (pull H k).Monic := h.target.map _
  have hd : (pull H k).natDegree = H.natDegree := h.target.natDegree_map _
  refine hm.irreducible_iff_natDegree.mpr ⟨fun he => ?_,fun g j hg hj he => ?_⟩
  · rw [he,natDegree_one] at hd
    exact h.degree.ne' hd.symm
  have he' : g.natDegree + j.natDegree = H.natDegree := by
    rw [← natDegree_mul hg.ne_zero hj.ne_zero,he,hd]
  have hv : F ∣ eliminate Q R k g * eliminate Q R k j := by
    apply propagate h.denom h.source h.irreducible
    intro x hr
    have hf : (atValue F x).natDegree ≠ 0 := (h.source.natDegree_map _).trans_ne h.positive.ne'
    obtain ⟨y,hy⟩ := IsAlgClosed.exists_root (atValue F x) (degree_ne_of_natDegree_ne hf)
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (Q.eval₂ (algebraMap E ℂ) x / R.eval₂ (algebraMap E ℂ) x) hk
    have ht' : R.eval₂ (algebraMap E ℂ) x * t^k = Q.eval₂ (algebraMap E ℂ) x := by rw [ht,mul_div_cancel₀ _ hr]
    have hh := h.image x y _ ht' hy
    rw [← atValue_pull,← he,atValue,Polynomial.map_mul,eval_mul,mul_eq_zero] at hh
    refine ⟨y,hy,?_⟩
    rw [atValue,Polynomial.map_mul,eval_mul,mul_eq_zero]
    exact hh.imp (fun hv => (eliminate_iff Q R hk g hr).mpr ⟨t,ht',hv⟩)
      (fun hv => (eliminate_iff Q R hk j hr).mpr ⟨t,ht',hv⟩)
  rcases h.irreducible.prime.dvd_mul.mp hv with h'|h'
  · have ht := degree_of_elimination h hk hg h'
    right
    omega
  have ht := degree_of_elimination h hk hj h'
  left
  omega

omit h hk

theorem power_of_separable (hm : F.Monic) (hd : 0 < F.natDegree) (hi : Irreducible F)
    (hs : (atValue F 0).Separable) (k : ℕ) (hk : 0 < k) : Irreducible (pull F k) := by
  have h : Correspondence F F X 1 := by
    refine ⟨hm,hd,hi,one_ne_zero,hm,hd,hs,?_,fun y hy => ⟨0,by simp,by simp,hy⟩⟩
    intro x y t ht hy
    simp only [eval₂_one,one_mul,eval₂_X] at ht
    rwa [ht]
  exact h.power hk

end
end ZilberPink.CycloSpecialization
