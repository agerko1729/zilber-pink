import ZilberPink.UFComponents
import ZilberPink.PrimeChartStep

/-!
# Classical density of affine coordinate projections
-/

namespace ZilberPink.PrimeChart

open Coordinates MvPolynomial Filter
open scoped Topology

variable {n d : ℕ}

theorem frequently_in_tail_image (P : Spec (d+1)) {x : Vec d} (hx : x ∈ locus (tail P)) :
    ∃ᶠ v in 𝓝 x, ∃ z : ℂ, Fin.cons z v ∈ locus P := by
  rcases step P with h | ⟨f,_,hl,hf,h⟩
  · exact fun he => he.self_of_nhds ⟨0,h 0 x hx⟩
  have hd : f.natDegree ≠ 0 := by
    intro he
    apply hf
    rw [Polynomial.eq_C_of_natDegree_eq_zero he,Polynomial.derivative_C,map_zero]
    exact P.asIdeal.zero_mem
  refine (frequently_mem_locus_ne (tail P) hx hl).mono fun y hy => ?_
  have hd' : (f.map (eval y)).natDegree ≠ 0 := by
    rwa [Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hy.2]
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (f.map (eval y)) (Polynomial.degree_ne_of_natDegree_ne hd')
  refine ⟨z,h z y hy.1 hy.2 ?_⟩
  rw [Polynomial.eval₂_eq_eval_map]
  exact hz

theorem coordinate_image_meets (P : Spec n) {d : ℕ} (j : Fin d ↪ Fin n) (U : Set (Vec d))
    (ho : IsOpen U) (x : Vec d) (hx : x ∈ U)
    (hx' : x ∈ locus (PrimeSpectrum.comap (rename j).toRingHom P)) :
    ∃ y ∈ locus P, y ∘ j ∈ U := by
  classical
  by_cases hs : Function.Surjective j
  · let e := Equiv.ofBijective j ⟨j.injective,hs⟩
    refine ⟨x ∘ e.symm,fun p hp => ?_,?_⟩
    · rw [← eval_rename]
      apply hx'
      change rename j (rename e.symm p) ∈ P.asIdeal
      rw [rename_rename,show (j : Fin d → Fin n) ∘ e.symm = id from funext e.apply_symm_apply,rename_id]
      exact hp
    have he : (x ∘ e.symm) ∘ j = x := funext fun i => congrArg x (e.symm_apply_apply i)
    rwa [he]
  have hlt : d < n := by
    simpa only [Fintype.card_fin] using Fintype.card_lt_of_injective_not_surjective _ j.injective hs
  obtain ⟨k,hk⟩ : ∃ k, k ∉ Set.range j := not_forall.mp hs
  let i : Fin (d+1) ↪ Fin n := ⟨Fin.cons k j,Fin.cons_injective_iff.mpr ⟨hk,j.injective⟩⟩
  have he (y : Vec n) : Fin.tail (y ∘ i) = y ∘ j := by
    rw [show y ∘ i = Fin.cons (y k) (y ∘ j) from Fin.comp_cons ..,Fin.tail_cons]
  let Q := PrimeSpectrum.comap (rename i).toRingHom P
  have hy (y : Vec n) (hy : y ∈ locus P) : y ∘ i ∈ locus Q :=
    fun q hq => (eval_rename _ _ _).symm.trans (hy _ hq)
  have ht : x ∈ locus (tail Q) := by
    intro q hq
    apply hx'
    change rename j q ∈ P.asIdeal
    apply (mem_prime_iff P _).mpr
    intro y hy'
    rw [eval_rename,← he]
    exact mem_tail (hy y hy') _ hq
  obtain ⟨v,⟨z,hz⟩,hv⟩ := ((frequently_in_tail_image Q ht).and_eventually (ho.mem_nhds hx)).exists
  have hc : Continuous (Fin.tail : Vec (d+1) → Vec d) := continuous_pi fun i => continuous_apply i.succ
  obtain ⟨y,hy',hw⟩ := coordinate_image_meets P i (Fin.tail ⁻¹' U) (ho.preimage hc) (Fin.cons z v)
    (by simpa using hv) hz
  change Fin.tail (y ∘ i) ∈ U at hw
  exact ⟨y,hy',he y ▸ hw⟩
termination_by n - d
decreasing_by omega

end ZilberPink.PrimeChart
