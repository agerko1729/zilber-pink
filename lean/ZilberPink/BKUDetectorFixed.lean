import ZilberPink.ComparisonTensorVectors

/-!
# Point-group invariants in padded tensors of total weight zero

The padded tensor has a nonzero integral column fixed by every
matrix. Comparing with this column removes scalar ambiguity.
-/

namespace ZilberPink.Coordinates.Tensor.BKUDetector

open Set Matrix
noncomputable section

variable {r m k : ℕ} {a : Fin r → ℤ} {B : Mat r}

def Fixed (G : Set (Mat r)) (v : Word r m k → ℂ) : Prop :=
  ∀ T ∈ G, (rho m k T).mulVec v = v

def emptyWord (r m k : ℕ) : Word r m k :=
  fun _ => (fun _ => none, fun _ => none)

theorem emptyColumn (T : Mat r) :
    (rho m k T).mulVec (Pi.single (emptyWord r m k) 1) = Pi.single (emptyWord r m k) 1 := by
  let s := emptyWord r m k
  have e (x : Word r m k) : rho m k T x s = rho m k 1 x s := by
    unfold rho Plucker.power
    apply Finset.prod_congr rfl
    intro l _
    unfold Stack.block
    split
    · apply Finset.prod_congr rfl
      intro j _
      change pad T ((x l).1 j) none = pad 1 ((x l).1 j) none
      cases (x l).1 j <;> rfl
    · rfl
  funext x
  change dotProduct (rho m k T x) (Pi.single s 1) = _
  rw [dotProduct_single, mul_one, e, rho_one, Matrix.one_apply]
  simp only [Pi.single_apply, s]

theorem hodge_iff_fixed (hB : B.det ≠ 0) (v : Word r m k → ℂ) :
    v ∈ hodgeVectors 0 a B m k 0 ↔ IntegralVec v ∧ Fixed (pointGroup 0 a B) v := by
  constructor
  · intro hv
    let s := emptyWord r m k
    let u : Word r m k → ℂ := Pi.single s 1
    have hu : u ∈ hodgeVectors 0 a B m k 0 := by
      apply (mem_hodgeVectors_iff_eigen hB u).mpr
      refine ⟨?_, fun z _ => ?_⟩
      · intro i
        by_cases h : i = s
        · exact ⟨1,by simp [u,h]⟩
        · exact ⟨0,by simp [u,h]⟩
      · simpa only [zpow_zero, one_smul] using (emptyColumn (m := m) (k := k) (torusOperator 0 a B z))
    have hb : ∀ i : Fin 2, ![v,u] i ∈ hodgeVectors 0 a B m k 0 := by
      intro i
      fin_cases i
      · exact hv
      · exact hu
    refine ⟨hv.1,fun T hT => ?_⟩
    obtain ⟨c,_,hc⟩ := common_scalar_of_hodgeVectors hB hb T hT
    have he : (rho m k T).mulVec u = c • u := hc 1
    have eh : (rho m k T).mulVec u = u := emptyColumn T
    have ec : c = 1 := by simpa [u] using congrFun (he.symm.trans eh) s
    simpa only [Matrix.cons_val_zero,ec,one_smul] using hc 0
  · rintro ⟨hi,hf⟩
    refine (mem_hodgeVectors_iff_eigen hB v).mpr ⟨hi,fun z hz => ?_⟩
    rw [zpow_zero,one_smul]
    exact hf _ (torus_le_pointGroup _ _ _ (torusOperator_mem 0 a B hB hz))

end
end ZilberPink.Coordinates.Tensor.BKUDetector
