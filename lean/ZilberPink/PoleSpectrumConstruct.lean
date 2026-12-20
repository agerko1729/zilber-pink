import ZilberPink.PoleSpectrumEquation

/-!
# Realizing the numerator of a normalized equation with auxiliary sites
-/

namespace ZilberPink.ScottMotion.RealSites.PoleData

open Set Function Coordinates Fuchsian Fuchsian.Infinitesimal
open Equations Equations.Filtered PlaneFlag PathCover
noncomputable section

variable {n r : ℕ}

variable {P : Finset ℂ} {D : ℝ}

theorem Config.polynomial_table (hp : Config D P) (hD : 0 < D) (hd : D ≤ 1)
    (hr : 0 < r) (N : PolMat r) :
    ∃ Q : Finset ℂ, P ⊆ Q ∧ Config D Q ∧ r ≤ Q.card ∧
      (∀ i j, (N i j).natDegree < Q.card) ∧
      ∀ i j (k : ℕ), ∃ u : Label → ℂ, (∀ t, u t ∈ Q ∧ u t ≠ 0) ∧ value u = (N i j).coeff k := by
  obtain ⟨b,hb⟩ := (finite_range (fun t : Fin r × Fin r => (N t.1 t.2).natDegree)).bddAbove
  have he (i j) : (N i j).natDegree ≤ b := hb ⟨(i,j),rfl⟩
  let α := Fin r × Fin r × Fin (b+1)
  let f : α → ℂ := fun t => (N t.1 t.2.1).coeff t.2.2.val
  obtain ⟨Q,hq,hQ,hc,u,hu,hv⟩ := hp.table hD hd f
  have hl : b+1 ≤ Q.card := by
    have h := Fintype.card_le_of_injective (fun i : Fin (b+1) => (⟨0,hr⟩,⟨0,hr⟩,i) : Fin (b+1) → α)
      (fun _ _ h => congrArg (fun t : α => t.2.2) h)
    simpa only [Fintype.card_fin] using h.trans hc
  have hm : r ≤ Q.card := by
    have h := Fintype.card_le_of_injective (fun i : Fin r => (i,i,0) : Fin r → α)
      (fun _ _ h => congrArg Prod.fst h)
    simpa only [Fintype.card_fin] using h.trans hc
  refine ⟨Q,hq,hQ,hm,fun i j => (Nat.lt_succ_of_le (he i j)).trans_le hl,fun i j k => ?_⟩
  by_cases hk : k < b+1
  · let t : α := (i,j,⟨k,hk⟩)
    exact ⟨u t,hu t,hv t⟩
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((he i j).trans_lt (by omega))]
  exact ⟨fun _ => 1,fun _ => ⟨hQ.1.1.2.1,one_ne_zero⟩,by simp [value,ratio]⟩

theorem Config.exists_pattern (hp : Config D P) (hD : 0 < D) (hd : D ≤ 1)
    (hr : 0 < r) (N : PolMat r) :
    ∃ n, r ≤ n ∧ ∃ (p : Pattern n r) (x : Vec n), Injective x ∧ Config D (Finset.univ.image x) ∧
      (∀ i j k t, x (p.2 i j k t) ≠ 0) ∧ p.sites x = P ∧
      p.system x = fun z => (poles P z)⁻¹ • evaluate N z := by
  classical
  obtain ⟨Q,hq,hQ,hn,hm,hv⟩ := hp.polynomial_table hD hd hr N
  let e : Fin Q.card ≃ ↥Q := (Fintype.equivFinOfCardEq (Fintype.card_coe Q)).symm
  let x : Vec Q.card := fun i => (e i).val
  have hx : Injective x := Subtype.val_injective.comp e.injective
  have hh : Finset.univ.image x = Q := by
    ext z
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
    exact ⟨fun ⟨i,hi⟩ => hi ▸ (e i).property,fun hz => ⟨e.symm ⟨z,hz⟩,by simp [x]⟩⟩
  choose u hu hv using hv
  let g := fun i j (k : Fin Q.card) t => e.symm ⟨u i j k.val t,(hu i j k.val t).1⟩
  let p : Pattern Q.card r := ⟨Finset.univ.filter (fun i => x i ∈ P),g⟩
  have ha (i j k t) : x (p.2 i j k t) = u i j k.val t := by simp [p,x,g]
  have hs : p.sites x = P := by
    ext z
    simp only [Pattern.sites,p,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    refine ⟨fun ⟨i,hi,h⟩ => h ▸ hi,fun hz => ?_⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (hh.symm ▸ hq hz)
    exact ⟨i,hz,rfl⟩
  have hc (i j k) : p.coefficient x i j k = (N i j).coeff k.val := by
    unfold Pattern.coefficient
    rw [show x ∘ p.2 i j k = u i j k.val from funext (ha i j k),hv]
  refine ⟨Q.card,hn,p,x,hx,hh.symm ▸ hQ,fun i j k t => (ha i j k t).trans_ne (hu _ _ _ t).2,hs,?_⟩
  funext z
  ext i j
  change (poles (p.sites x) z)⁻¹ * _ = (poles P z)⁻¹ * (N i j).eval z
  rw [hs,Polynomial.eval_eq_sum_range' (hm i j),←Fin.sum_univ_eq_sum_range]
  simp only [hc]

end
end ZilberPink.ScottMotion.RealSites.PoleData
