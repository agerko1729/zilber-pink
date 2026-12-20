import ZilberPink.BKUDetectorHeight

/-!
# One fixed tensor format for every point with given Hodge numbers

Padding the detecting vector with copies of the invariant empty
word leaves its line stabilizer unchanged. Hence one fixed format
suffices even if the original detectors have different lengths.
-/

namespace ZilberPink.Coordinates.Tensor.BKUDetector

open Set
noncomputable section

variable {r m k l : ℕ} {G : Set (Mat r)}

private def extend (l : ℕ) (v : Word r m k → ℂ) : Word r m (k+l) → ℂ :=
  fun s => v (s ∘ Fin.castAdd l) * (if s ∘ Fin.natAdd k = emptyWord r m l then 1 else 0)

private theorem extend_at (v : Word r m k → ℂ) (i : Word r m k) :
    extend l v (Fin.append i (emptyWord r m l)) = v i := by
  simp [extend,Function.comp_def]

private theorem extend_integral {v : Word r m k → ℂ} (h : IntegralVec v) : IntegralVec (extend l v) := by
  intro s
  by_cases e : s ∘ Fin.natAdd k = emptyWord r m l
  · simpa [extend,e] using h (s ∘ Fin.castAdd l)
  · exact ⟨0,by simp [extend,e]⟩

private theorem rho_extend (T : Mat r) (v : Word r m k → ℂ) :
    (rho m (k+l) T).mulVec (extend l v) = extend l ((rho m k T).mulVec v) := by
  let u : Word r m l → ℂ := Pi.single (emptyWord r m l) 1
  have he : (rho m l T).mulVec u = u := emptyColumn T
  funext s
  have ha (w : Word r m k → ℂ) : extend l w s = w (s ∘ Fin.castAdd l) * u (s ∘ Fin.natAdd k) := by
    simp only [extend,u,Pi.single_apply]
  rw [ha,← he]
  change (∑ t, rho m (k+l) T s t * extend l v t) =
    (∑ i, rho m k T (s ∘ Fin.castAdd l) i * v i) * (∑ j, rho m l T (s ∘ Fin.natAdd k) j * u j)
  rw [← Equiv.sum_comp (Fin.appendEquiv k l),Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change rho m (k+l) T s (Fin.append i j) * extend l v (Fin.append i j) = _
  have hr : rho m (k+l) T s (Fin.append i j) =
      rho m k T (s ∘ Fin.castAdd l) i * rho m l T (s ∘ Fin.natAdd k) j := by
    unfold rho Plucker.power
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left,Fin.append_right,Function.comp_apply]
  have hv : extend l v (Fin.append i j) = v i * u j := by
    simp only [extend,Function.comp_def,Fin.append_left,Fin.append_right,u,Pi.single_apply]
  rw [hr,hv,mul_mul_mul_comm]

private theorem extend_eq_smul (v w : Word r m k → ℂ) (c : ℂ) :
    extend l v = c • extend l w ↔ v = c • w := by
  constructor
  · intro h
    funext i
    simpa only [extend_at,Pi.smul_apply] using congrFun h (Fin.append i (emptyWord r m l))
  · rintro rfl
    funext i
    simp only [extend,Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem exists_detector_exact (D : LineDetector G) (hk : D.k ≤ k) :
    ∃ E : LineDetector G, E.m = D.m ∧ E.k = k := by
  let l := k-D.k
  have hn : extend l D.v ≠ 0 := by
    intro h
    apply D.ne
    funext i
    simpa only [extend_at,Pi.zero_apply] using congrFun h (Fin.append i (emptyWord r D.m l))
  let E : LineDetector G :=
    { m := D.m
      k := D.k+l
      v := extend l D.v
      integral := extend_integral D.integral
      ne := hn
      detects := fun T => by simp only [rho_extend,extend_eq_smul,D.detects T] }
  exact ⟨E,rfl,show D.k+(k-D.k) = k by omega⟩

theorem hasShortDetector_of_format {w : ℤ} {a : Fin r → ℤ} {B : Mat r} {H : ℝ} (hB : B.det ≠ 0)
    (h : let t := basisFormats r (MatrixWords.characterDegree w a)
      Short (pointGroup w a B) t.1 t.2 H) :
    let t := basisFormats r (MatrixWords.characterDegree w a)
    HasShortDetector (pointGroup w a B) t.1 t.2 H := by
  obtain ⟨D,hm,hk⟩ := exists_detector_in_basisFormats (w := w) (a := a) hB
  obtain ⟨E,he,hh⟩ := exists_detector_exact D hk
  exact ⟨E,(he.trans hm).le,hh.le,by rw [he,hm,hh]; exact h⟩

end
end ZilberPink.Coordinates.Tensor.BKUDetector
