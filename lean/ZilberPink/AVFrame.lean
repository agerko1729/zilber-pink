import ZilberPink.AVEmbedding
import ZilberPink.Plucker

/-!
# Frames on torus-invariant subspaces

Distinct characters can be separated by torus elements. If an
invariant space contains a finite sum of pure vectors, it contains
each summand. This gives a splitting frame at a chosen center.
-/

namespace ZilberPink.Coordinates

variable {r s : ℕ} {a : Fin r → ℤ} {B : Mat r}

private theorem summands_mem (U : Submodule ℂ (Vec r))
    (ht : ∀ z : ℂ, z ≠ 0 → Set.MapsTo (torusOperator 0 a B z).mulVec U U)
    (F : Finset ℤ) (v : ℤ → Vec r)
    (he : ∀ p ∈ F, ∀ z : ℂ, z ≠ 0 → (torusOperator 0 a B z).mulVec (v p) = (z / star z) ^ p • v p)
    (hv : ∑ p ∈ F, v p ∈ U) : ∀ p ∈ F, v p ∈ U := by
  induction F using Finset.induction_on generalizing v with
  | empty => simp
  | @insert q F hq ih =>
    have hF (p : ℤ) (hp : p ∈ F) : v p ∈ U := by
      obtain ⟨z, hz, hn⟩ : ∃ z : ℂ, z ≠ 0 ∧ (z / star z) ^ p ≠ (z / star z) ^ q := by
        by_contra! h
        exact hq (torus_character_injective h ▸ hp)
      let d (j : ℤ) := (z / star z) ^ j - (z / star z) ^ q
      have hm : ∑ j ∈ F, d j • v j ∈ U := by
        have hi := U.sub_mem (ht z hz hv) (U.smul_mem ((z / star z) ^ q) hv)
        rw [Matrix.mulVec_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert hq,
          he q (Finset.mem_insert_self ..) z hz, sub_self, zero_add] at hi
        have hj : ∑ j ∈ F, d j • v j =
            ∑ j ∈ F, ((torusOperator 0 a B z).mulVec (v j) - (z / star z) ^ q • v j) :=
          Finset.sum_congr rfl fun j hj => by
            rw [he _ (Finset.mem_insert_of_mem hj) z hz, ← sub_smul]
        rw [hj]
        exact hi
      have hh := ih (fun j => d j • v j) (fun j hj t ht' => by
        rw [Matrix.mulVec_smul, he j (Finset.mem_insert_of_mem hj) t ht', smul_comm]) hm p hp
      have hne : d p ≠ 0 := sub_ne_zero.mpr hn
      simpa [hne] using U.smul_mem (d p)⁻¹ hh
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · rw [Finset.sum_insert hq] at hv
      simpa only [add_sub_cancel_right] using U.sub_mem hv (U.sum_mem hF)
    · exact hF p hp

namespace IntegralEmbedding

variable (E : IntegralEmbedding r s)

theorem exists_frame (hB : B.det ≠ 0)
    (ht : ∀ z : ℂ, z ≠ 0 → Set.MapsTo (torusOperator 0 a B z).mulVec E.space E.space) :
    ∃ (b : Fin s → ℤ) (C : Mat s), C.det ≠ 0 ∧ E.Compatible a B b C := by
  let S := {v : Vec s | ∃ p, E.A.mulVec v ∈ piece a B p}
  have hs : Submodule.span ℂ S = ⊤ := by
    apply top_unique
    intro v _
    let F := Finset.univ.image a
    let u := hodgeComponent a B (E.A.mulVec v)
    have he : ∑ p ∈ F, u p = E.A.mulVec v := sum_hodgeComponent a hB _
    have hp (p) : u p ∈ piece a B p := hodgeComponent_mem ..
    have hm := summands_mem E.space ht F u (fun p _ => (weightZero_piece_iff hB p _).mp (hp p))
      (he.symm ▸ E.mem_space v)
    rw [← E.leftInverse v, ← he, Matrix.mulVec_sum]
    refine Submodule.sum_mem _ fun p h => Submodule.subset_span ⟨p, ?_⟩
    rw [E.project (hm p h)]
    exact hp p
  have hn : Module.finrank ℂ (Submodule.span ℂ S) = s := by rw [hs, finrank_top]; simp [Vec]
  have hu := Submodule.exists_fun_fin_finrank_span_eq ℂ S
  rw [hn] at hu
  obtain ⟨v,hv,_,hi⟩ := hu
  choose b hb using hv
  let C : Mat s := fun i j => v j i
  have hc : C.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_cols_iff_isUnit.mp (show LinearIndependent ℂ C.col from hi))).ne_zero
  exact ⟨b,C,hc, WeightZeroMap.of_columns hc hB hb⟩

theorem induce {T : Mat r} (ht : Set.MapsTo T.mulVec E.space E.space) :
    E.A * (E.L * T * E.A) = T * E.A := by
  rw [Matrix.mul_assoc E.L]
  ext i j
  have hj : E.A.col j ∈ E.space := by
    rw [← Matrix.mulVec_single_one]
    exact E.mem_space _
  exact congrFun (E.project (ht hj)) i

theorem induced_det_ne {T : Mat r} (hd : T.det ≠ 0) (ht : Set.MapsTo T.mulVec E.space E.space) :
    (E.L * T * E.A).det ≠ 0 := by
  have hi : Function.Injective ((E.L * T * E.A).mulVec) := by
    intro u v he
    have hh := congrArg E.A.mulVec he
    simp only [Matrix.mulVec_mulVec, E.induce ht] at hh
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hh
    exact E.injective (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr hd)) hh)
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hi)).ne_zero

theorem move_frame {B' T : Mat r} {b : Fin s → ℤ} {C : Mat s} (hB : B.det ≠ 0)
    (hB' : B'.det ≠ 0) (hC : C.det ≠ 0) (he : E.Compatible a B b C)
    (hd : T.det ≠ 0) (ht : Set.MapsTo T.mulVec E.space E.space) (hm : WeightZeroMap T a B a B') :
    ∃ C', C'.det ≠ 0 ∧ E.Compatible a B' b C' := by
  let C' := (E.L * T * E.A) * C
  have hc : C'.det ≠ 0 := by
    unfold C'
    rw [Matrix.det_mul]
    exact mul_ne_zero (E.induced_det_ne hd ht) hC
  refine ⟨C', hc, WeightZeroMap.of_columns hc hB' fun j => ?_⟩
  unfold C'
  rw [← Matrix.mul_assoc, E.induce ht, Matrix.mul_assoc]
  exact hm.maps_piece hB hB' _ (WeightZeroMap.maps_piece he hC hB _ (column_in_piece b C j))

end IntegralEmbedding
end ZilberPink.Coordinates
