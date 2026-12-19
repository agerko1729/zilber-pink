import ZilberPink.Detector
import Mathlib.Algebra.BigOperators.Fin

/-!
# A line detector from a common eigenfamily

Two extra column indices per tensor factor store the label of a family
member. Their row indices use the fixed vector of the padded representation.
The copies therefore have disjoint supports and retain the same action.
-/

noncomputable section

namespace ZilberPink.Coordinates.Tensor

variable {r m k n : ℕ}

private def tag (x : Word r m k) : Word r m (k + k) :=
  fun i => (fun _ => none, Fin.append (fun j => (x j).1) (fun j => (x j).2) i)

private theorem tag_inj : Function.Injective (tag (r := r) (m := m) (k := k)) := by
  intro x y h
  funext i
  apply Prod.ext
  · simpa only [tag, Fin.append_left] using congrArg Prod.snd (congrFun h (Fin.castAdd k i))
  · simpa only [tag, Fin.append_right] using congrArg Prod.snd (congrFun h (Fin.natAdd k i))

private theorem rho_tag (T : Mat r) (x : Word r m (k + k)) (y : Word r m k) :
    rho m (k + k) T x (tag y) = if x = tag y then 1 else 0 := by
  have he : rho m (k + k) T x (tag y) = rho m (k + k) 1 x (tag y) := by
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
  rw [he, rho_one, Matrix.one_apply]

private abbrev Long (r m k : ℕ) := Word r m (k + (k + k))

private def front (x : Long r m k) : Word r m k := fun i => x (Fin.castAdd (k + k) i)
private def back (x : Long r m k) : Word r m (k + k) := fun i => x (Fin.natAdd k i)

private theorem rho_append (T : Mat r) (x : Long r m k) (y z : Word r m k) :
    rho m (k + (k + k)) T x (Fin.append y (tag z)) =
      if back x = tag z then rho m k T (front x) y else 0 := by
  have he : rho m (k + (k + k)) T x (Fin.append y (tag z)) =
      rho m k T (front x) y * rho m (k + k) T (back x) (tag z) := by
    unfold rho Plucker.power
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right, front, back]
  rw [he, rho_tag, mul_ite, mul_one, mul_zero]

variable (e : Fin n ↪ Word r m k) (b : Fin n → Word r m k → ℂ)

private def stack : Long r m k → ℂ :=
  ∑ i, ∑ y, Pi.single (Fin.append y (tag (e i))) (b i y)

private theorem act_stack (T : Mat r) (x : Long r m k) :
    (rho m (k + (k + k)) T).mulVec (stack e b) x =
      ∑ i, if back x = tag (e i) then (rho m k T).mulVec (b i) (front x) else 0 := by
  let L : (Long r m k → ℂ) →ₗ[ℂ] ℂ :=
    (LinearMap.proj x).comp (rho m (k + (k + k)) T).mulVecLin
  change L (stack e b) = _
  simp only [stack, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hh (y : Word r m k) : L (Pi.single (Fin.append y (tag (e i))) (b i y)) =
      (if back x = tag (e i) then rho m k T (front x) y else 0) * b i y := by
    change dotProduct _ _ = _
    rw [dotProduct_single, rho_append]
  simp_rw [hh]
  by_cases h : back x = tag (e i)
  · simp only [if_pos h]
    rfl
  · simp only [if_neg h, zero_mul, Finset.sum_const_zero]

private theorem act_stack_eq (T : Mat r) (x : Long r m k) (i : Fin n)
    (h : back x = tag (e i)) :
    (rho m (k + (k + k)) T).mulVec (stack e b) x = (rho m k T).mulVec (b i) (front x) := by
  rw [act_stack, Finset.sum_eq_single i, if_pos h]
  · intro j _ hji
    exact if_neg (fun hj => hji (e.injective (tag_inj (hj.symm.trans h))))
  · simp

private theorem act_stack_zero (T : Mat r) (x : Long r m k) (h : ¬ ∃ i, back x = tag (e i)) :
    (rho m (k + (k + k)) T).mulVec (stack e b) x = 0 := by
  rw [act_stack]
  exact Finset.sum_eq_zero (fun i _ => if_neg (fun hi => h ⟨i, hi⟩))

private theorem stack_eq (x : Long r m k) (i : Fin n) (h : back x = tag (e i)) :
    stack e b x = b i (front x) := by
  simpa only [rho_one, Matrix.one_mulVec] using act_stack_eq e b 1 x i h

private theorem stack_zero (x : Long r m k) (h : ¬ ∃ i, back x = tag (e i)) :
    stack e b x = 0 := by
  simpa only [rho_one, Matrix.one_mulVec] using act_stack_zero e b 1 x h

private theorem stack_at (i : Fin n) (y : Word r m k) :
    stack e b (Fin.append y (tag (e i))) = b i y := by
  have h : back (Fin.append y (tag (e i))) = tag (e i) := funext (Fin.append_right _ _)
  rw [stack_eq e b _ i h]
  exact congrArg (b i) (funext (Fin.append_left _ _))

private theorem stack_iff (T : Mat r) (c : ℂ) :
    (rho m (k + (k + k)) T).mulVec (stack e b) = c • stack e b ↔
      ∀ i, (rho m k T).mulVec (b i) = c • b i := by
  constructor
  · intro h i
    funext y
    let x := Fin.append y (tag (e i))
    have hx : back x = tag (e i) := funext (Fin.append_right _ _)
    have hy : front x = y := funext (Fin.append_left _ _)
    have he := congrFun h x
    rwa [act_stack_eq e b T x i hx, Pi.smul_apply, stack_eq e b x i hx, hy] at he
  · intro h
    funext x
    by_cases hx : ∃ i, back x = tag (e i)
    · obtain ⟨i, hi⟩ := hx
      rw [act_stack_eq e b T x i hi, Pi.smul_apply, stack_eq e b x i hi, h i, Pi.smul_apply]
    · rw [act_stack_zero e b T x hx, Pi.smul_apply, stack_zero e b x hx, smul_zero]

private theorem stack_dot (T : Mat r) :
    dotProduct (stack e b) ((rho m (k + (k + k)) T).mulVec (stack e b)) =
      ∑ i, dotProduct (b i) ((rho m k T).mulVec (b i)) := by
  let u := (rho m (k + (k + k)) T).mulVec (stack e b)
  change dotProduct (stack e b) u = _
  simp only [stack, sum_dotProduct, single_dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro y _
  have hh : back (Fin.append y (tag (e i))) = tag (e i) := funext (Fin.append_right _ _)
  have hf : front (Fin.append y (tag (e i))) = y := funext (Fin.append_left _ _)
  change b i y * u (Fin.append y (tag (e i))) = _
  unfold u
  rw [act_stack_eq e b T _ i hh, hf]

variable {G : Set (Mat r)}

/-- Stack integral vectors on which each group element acts by the same
scalar. If their span contains a detector, the stack is itself a detector. -/
theorem LineDetector.exists_stack_dot (D : LineDetector G) {n : ℕ} {H : ℝ}
    (hn : n ≤ Fintype.card (Word r D.m D.k)) (b : Fin n → Word r D.m D.k → ℂ)
    (hi : ∀ j, IntegralVec (b j)) (hb : ∀ j l, ‖b j l‖ ≤ H)
    (hv : D.v ∈ Submodule.span ℂ (Set.range b))
    (he : ∀ T ∈ G, ∃ c : ℂ, c ≠ 0 ∧ ∀ i, (rho D.m D.k T).mulVec (b i) = c • b i) :
    ∃ d : LineDetector G, d.m = D.m ∧ d.k = D.k + (D.k + D.k) ∧
      (∀ i, ‖d.v i‖ ≤ H) ∧ ∀ T, dotProduct d.v ((rho d.m d.k T).mulVec d.v) =
        ∑ i, dotProduct (b i) ((rho D.m D.k T).mulVec (b i)) := by
  classical
  let e := (Fin.castLEEmb hn).trans (Fintype.equivFin (Word r D.m D.k)).symm.toEmbedding
  have hne : ∃ i j, b i j ≠ 0 := by
    by_contra! h
    have hs : Submodule.span ℂ (Set.range b) ≤ ⊥ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact funext (h i)
    exact D.ne (hs hv)
  obtain ⟨i, j, hnz⟩ := hne
  have hH := (norm_nonneg _).trans (hb i j)
  have hs (x : Long r D.m D.k) : (∃ z : ℤ, (z : ℂ) = stack e b x) ∧ ‖stack e b x‖ ≤ H := by
    by_cases hx : ∃ u, back x = tag (e u)
    · obtain ⟨u, hu⟩ := hx
      rw [stack_eq e b x u hu]
      exact ⟨hi u _, hb u _⟩
    · rw [stack_zero e b x hx, norm_zero]
      exact ⟨⟨0, Int.cast_zero⟩, hH⟩
  have hn' : stack e b ≠ 0 := by
    intro h
    exact hnz ((stack_at e b i j).symm.trans (congrFun h _))
  refine ⟨⟨D.m, D.k + (D.k + D.k), stack e b, fun x => (hs x).1, hn', ?_⟩,
    rfl, rfl, (fun x => (hs x).2), stack_dot e b⟩
  intro T
  constructor
  · intro h
    obtain ⟨c, hc, hc'⟩ := he T h
    exact ⟨((D.detects T).mp h).1, c, hc, (stack_iff e b T c).mpr hc'⟩
  · rintro ⟨ht, c, hc, hc'⟩
    refine (D.detects T).mpr ⟨ht, c, hc, ?_⟩
    have hi' := (stack_iff e b T c).mp hc'
    refine LinearMap.eqOn_span (f := (rho D.m D.k T).mulVecLin)
      (g := c • LinearMap.id) ?_ hv
    rintro _ ⟨u, rfl⟩
    exact hi' u

theorem LineDetector.exists_stack (D : LineDetector G) {n : ℕ} {H : ℝ}
    (hn : n ≤ Fintype.card (Word r D.m D.k)) (b : Fin n → Word r D.m D.k → ℂ)
    (hi : ∀ j, IntegralVec (b j)) (hb : ∀ j l, ‖b j l‖ ≤ H)
    (hv : D.v ∈ Submodule.span ℂ (Set.range b))
    (he : ∀ T ∈ G, ∃ c : ℂ, c ≠ 0 ∧ ∀ i, (rho D.m D.k T).mulVec (b i) = c • b i) :
    ∃ d : LineDetector G, d.m = D.m ∧ d.k = D.k + (D.k + D.k) ∧ ∀ i, ‖d.v i‖ ≤ H := by
  obtain ⟨d, hm, hk, hu, _⟩ := D.exists_stack_dot hn b hi hb hv he
  exact ⟨d, hm, hk, hu⟩

end ZilberPink.Coordinates.Tensor
