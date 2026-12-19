import ZilberPink.ZLJacobian
import ZilberPink.ZLTests

/-!
# Maximizing the rank of low equations vanishing at a tuple

Work over one ultrafilter. Finitely many low equations give a
completed coordinate frame with the maximum possible number
of independent vanishing rows.
-/

namespace ZilberPink.Precision.Locus

open Filter MvPolynomial Separation Coordinates
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x : ℕ → Vec n}

structure System (L : Ultrafilter ℕ) (u : ℕ → ℕ) (x : ℕ → Vec n)
    (s : Finset (Fin n)) (p : ℕ → PolyField n) : Prop where
  low : ∀ i, LowHeight L u (fun a => p a i)
  zero : ∀ᶠ a in (L : Filter ℕ), ∀ i ∈ s, eval (x a) (p a i) = 0
  det : ∀ᶠ a in (L : Filter ℕ), (atPoint (p a) (x a)).det ≠ 0

structure MaximalSystem (L : Ultrafilter ℕ) (u : ℕ → ℕ) (x : ℕ → Vec n) where
  s : Finset (Fin n)
  p : ℕ → PolyField n
  system : System L u x s p
  det : ∀ a, (atPoint (p a) (x a)).det ≠ 0
  maximal : ∀ t q, System L u x t q → t.card ≤ s.card

theorem exists_maximalSystem (hu : Tendsto u (L : Filter ℕ) atTop) (x : ℕ → Vec n) :
    Nonempty (MaximalSystem L u x) := by
  classical
  let S := Finset.univ.filter (fun t : Finset (Fin n) => ∃ q, System L u x t q)
  have hS : S.Nonempty := by
    refine ⟨∅,Finset.mem_filter.mpr ⟨by simp,fun _ => X,lowHeight_X hu,by simp,?_⟩⟩
    exact .of_forall fun _ => by rw [atPoint_vars,Matrix.det_one]; exact one_ne_zero
  obtain ⟨s,hs,hm⟩ := Finset.exists_max_image S Finset.card hS
  obtain ⟨p,hp⟩ := (Finset.mem_filter.mp hs).2
  let q := fun a => if (atPoint (p a) (x a)).det ≠ 0 then p a else X
  have he : p =ᶠ[(L : Filter ℕ)] q := hp.det.mono fun a ha => (if_pos ha).symm
  have hd (a) : (atPoint (q a) (x a)).det ≠ 0 := by
    unfold q
    split
    · assumption
    rw [atPoint_vars,Matrix.det_one]
    exact one_ne_zero
  refine ⟨⟨s,q,⟨fun i => lowHeight_congr (hp.low i) (he.mono fun _ h => congrFun h i),?_,.of_forall hd⟩,
    hd,fun t r hr => hm t (Finset.mem_filter.mpr ⟨by simp,r,hr⟩)⟩⟩
  filter_upwards [hp.zero,he] with a ha hh
  rwa [← hh]

variable (M : MaximalSystem L u x)

theorem MaximalSystem.derivative_zero {q : ℕ → JetRing n} (hq : LowHeight L u q)
    (he : ∀ᶠ a in (L : Filter ℕ), eval (x a) (q a) = 0) (i : Fin n) (hi : i ∉ M.s) :
    ∀ᶠ a in (L : Filter ℕ), eval (x a) (lieDerivative (fields (M.p a) i) (q a)) = 0 := by
  classical
  by_contra hn
  have hd : ∀ᶠ a in (L : Filter ℕ), eval (x a) (lieDerivative (fields (M.p a) i) (q a)) ≠ 0 :=
    Ultrafilter.eventually_not.mpr hn
  let p := fun a => Function.update (M.p a) i (q a)
  have h : System L u x (insert i M.s) p := by
    refine ⟨fun j => ?_,?_,?_⟩
    · by_cases hj : j = i
      · simpa only [p,hj,Function.update_self] using hq
      simpa only [p,Function.update_of_ne hj] using M.system.low j
    · filter_upwards [M.system.zero,he] with a ha hv j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · simpa only [p,Function.update_self] using hv
      have hne : j ≠ i := fun e => hi (e ▸ h)
      simpa only [p,Function.update_of_ne hne] using ha j h
    simpa only [p,det_update] using hd
  have ht := M.maximal _ _ h
  rw [Finset.card_insert_of_notMem hi] at ht
  omega

theorem MaximalSystem.low_jac (hu : Tendsto u (L : Filter ℕ) atTop) :
    LowMatrix L u (fun a => jac (M.p a)) :=
  lowMatrix_of_entries hu fun i j => (M.system.low i).pderiv hu j

theorem MaximalSystem.low_fields (hu : Tendsto u (L : Filter ℕ) atTop) (i j : Fin n) :
    LowHeight L u (fun a => fields (M.p a) i j) := by
  simp only [fields,Matrix.col_apply,Matrix.adjugate_apply]
  apply LowMatrix.det _ hu
  apply lowMatrix_of_entries hu
  intro k l
  by_cases h : k = i
  · subst k
    simp only [Matrix.updateRow_self]
    by_cases he : l = j
    · subst l
      simpa using lowHeight_one (I := Fin n) hu
    simpa [he] using lowHeight_zero (I := Fin n) hu
  simpa only [Matrix.updateRow_ne h] using (M.low_jac hu).entry k l

end
end ZilberPink.Precision.Locus
