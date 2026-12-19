import ZilberPink.ACBMetric

/-!
# Limiting projections and their polarization

Projection identities, orthogonality, opposition and the
coordinate Cauchy inequalities survive passage to a
cluster point. The last inequalities rule out isotropic
nonzero vectors in any limiting layer.
-/

namespace ZilberPink.Coordinates.PuncturedLine

open Matrix Filter Set FixedPart SplitAnalytic FiniteMonodromy
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}

theorem parts_piece (hB : B.det ≠ 0) {v : Vec r} {q : ℤ} (hv : v ∈ piece a B q) (p : ℤ) :
    (parts a B p).mulVec v = if p = q then v else 0 := by
  rw [parts_apply,hodgeComponent]
  have he := (mem_columns hB _ _).mp hv
  by_cases h : p = q
  · subst p
    have hh : (fun j => if a j = q then B⁻¹.mulVec v j else 0) = B⁻¹.mulVec v := by
      funext j
      split
      · rfl
      · exact (he j ‹_›).symm
    rw [hh,mulVec_mulVec,B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hB),one_mulVec,if_pos rfl]
  have hh : (fun j => if a j = p then B⁻¹.mulVec v j else 0) = 0 := by
    funext j
    by_cases hj : a j = p
    · rw [if_pos hj,he j (by change a j ≠ q; rwa [hj])]
      rfl
    simp only [if_neg hj,Pi.zero_apply]
  rw [hh,mulVec_zero,if_neg h]

noncomputable def componentMass (w : ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (p : ℤ) (v : Vec r)
    (P : ℤ → Mat r) : ℝ := energy w p Q ((P p).mulVec v)

theorem continuous_componentMass (w : ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (p : ℤ) (v : Vec r) :
    Continuous (componentMass w Q p v) :=
  continuous_energy.comp ((continuous_apply p).matrix_mulVec continuous_const)

theorem componentMass_parts (w : ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (p : ℤ) (v : Vec r)
    (a : Fin r → ℤ) (B : Mat r) : componentMass w Q p v (parts a B) = mass w a Q B v p := by
  rw [componentMass,parts_apply,mass]

structure Splits (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (P : ℤ → Mat r) : Prop where
  sum_eq : ∀ v, ∑ p ∈ Finset.univ.image a, (P p).mulVec v = v
  comp : ∀ p q v, (P p).mulVec ((P q).mulVec v) = if p = q then (P q).mulVec v else 0
  conj : ∀ p v, star ((P p).mulVec v) = (P (w-p)).mulVec (star v)
  orthogonal : ∀ p q, p+q ≠ w → ∀ u v, pairing Q ((P p).mulVec u) ((P q).mulVec v) = 0
  nonneg : ∀ p v, 0 ≤ componentMass w Q p v P
  cauchy : ∀ p v i, ‖(P p).mulVec v i‖^2 ≤ componentMass w Q p (dualVector Q i) P * componentMass w Q p v P

theorem splits_parts (hB : Polarized w a Q B) : Splits w a Q (parts a B) where
  sum_eq v := by simp only [parts_apply,sum_hodgeComponent a hB.basis]
  comp p q v := parts_piece hB.basis (parts_apply a B q v ▸ hodgeComponent_mem ..) p
  conj p v := by rw [parts_apply,parts_apply,star_hodgeComponent hB]
  orthogonal p q hp u v := by
    rw [parts_apply,parts_apply]
    exact hB.orthogonal _ _ _ _ (hodgeComponent_mem ..) (hodgeComponent_mem ..) hp
  nonneg p v := by rw [componentMass_parts]; exact mass_nonneg hB v p
  cauchy p v i := by rw [componentMass_parts,componentMass_parts,parts_apply]; exact entry_sq_le_mass hB v p i

variable {P P' : ℤ → Mat r}

theorem Splits.of_cluster {α : Type*} {l : Filter α} {F : α → ℤ → Mat r}
    (hf : ∀ᶠ z in l, Splits w a Q (F z)) (hp : MapClusterPt P l F) : Splits w a Q P := by
  have hc (p : ℤ) (v : Vec r) : Continuous (fun T : ℤ → Mat r => (T p).mulVec v) :=
    (continuous_apply p).matrix_mulVec continuous_const
  have hu := continuous_componentMass w Q
  constructor
  · intro v
    exact (isClosed_eq (continuous_finsetSum _ fun p _ => hc p v) continuous_const).mem_of_mapClusterPt hp
      (hf.mono fun _ h => h.sum_eq v)
  · intro p q v
    have hd : Continuous (fun T : ℤ → Mat r => if p = q then (T q).mulVec v else 0) := by
      split
      · exact hc q v
      · exact continuous_const
    have hk : Continuous (fun T : ℤ → Mat r => (T p).mulVec ((T q).mulVec v)) :=
      (continuous_apply p).matrix_mulVec (hc q v)
    exact (isClosed_eq hk hd).mem_of_mapClusterPt hp
      (hf.mono fun _ h => h.comp p q v)
  · intro p v
    exact (isClosed_eq (hc p v).star (hc (w-p) (star v))).mem_of_mapClusterPt hp (hf.mono fun _ h => h.conj p v)
  · intro p q hn u v
    have hd : Continuous (fun T : ℤ → Mat r => pairing Q ((T p).mulVec u) ((T q).mulVec v)) := by
      simp only [pairing_eq_dotProduct]
      exact (hc p u).dotProduct (continuous_const.matrix_mulVec (hc q v))
    exact (isClosed_eq hd continuous_const).mem_of_mapClusterPt hp (hf.mono fun _ h => h.orthogonal p q hn u v)
  · intro p v
    exact (isClosed_le continuous_const (hu p v)).mem_of_mapClusterPt hp (hf.mono fun _ h => h.nonneg p v)
  intro p v i
  exact (isClosed_le (((continuous_apply i).comp (hc p v)).norm.pow 2)
    ((hu p (dualVector Q i)).mul (hu p v))).mem_of_mapClusterPt hp (hf.mono fun _ h => h.cauchy p v i)

theorem Splits.eq_zero (h : Splits w a Q P) {p : ℤ} {v : Vec r} (he : componentMass w Q p v P ≤ 0) :
    (P p).mulVec v = 0 := by
  funext i
  apply norm_eq_zero.mp
  have hh := (h.cauchy p v i).trans (mul_nonpos_of_nonneg_of_nonpos (h.nonneg p _) he)
  nlinarith only [hh]

theorem Splits.eq_of_le (h : Splits w a Q P) (h' : Splits w a Q P')
    (he : ∀ p v, componentMass w Q p v P ≤ componentMass w Q p v P') : P = P' := by
  have hk (p) (v) (hv : (P' p).mulVec v = 0) : (P p).mulVec v = 0 := by
    apply h.eq_zero
    simpa only [componentMass,hv,energy_zero] using he p v
  have ht (p) (v : Vec r) : (P p).mulVec v = (P' p).mulVec v := by
    let u := (P' p).mulVec v
    have hz (q) (hq : q ≠ p) : (P q).mulVec u = 0 :=
      hk q u ((h'.comp q p v).trans (if_neg hq))
    have hu : (P p).mulVec u = u := by
      have hh := h.sum_eq u
      by_cases hp : p ∈ Finset.univ.image a
      · rwa [Finset.sum_eq_single_of_mem p hp (fun q _ hq => hz q hq)] at hh
      rw [Finset.sum_eq_zero (fun q hq => hz q (ne_of_mem_of_not_mem hq hp))] at hh
      rw [← hh,mulVec_zero]
    have hv : (P p).mulVec (v-u) = 0 := hk p (v-u) (by
      rw [mulVec_sub,show (P' p).mulVec u = _ from h'.comp p p v,if_pos rfl,sub_self])
    rwa [mulVec_sub,hu,sub_eq_zero] at hv
  ext p i j
  simpa using congrFun (ht p (Pi.single j 1)) i

end ZilberPink.Coordinates.PuncturedLine
