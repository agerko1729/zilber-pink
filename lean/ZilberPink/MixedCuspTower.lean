import ZilberPink.MixedCuspSystem

/-!
# Projections to intersections of nested face conditions

First impose the smallest face condition. Each later projection
respects all earlier conditions by functoriality. Commutativity
of the projections is unnecessary.
-/

namespace ZilberPink.Coordinates.JointCusp.FaceSystem

open Matrix Set

variable {r k : ℕ} {N : Fin k → Mat r} (D : FaceSystem N)
    {I : Finset (Fin k)} {v : Vec r}

noncomputable def intersection (T : List (Finset (Fin k))) (a : Finset (Fin k) → ℤ) :=
  ⨅ I ∈ T, (D.chains I).level (a I)

theorem mem_intersection (T : List (Finset (Fin k))) (a : Finset (Fin k) → ℤ) (v : Vec r) :
    v ∈ D.intersection T a ↔ ∀ I ∈ T, v ∈ (D.chains I).level (a I) := by simp only [intersection,Submodule.mem_iInf]

theorem intersection_cons (T : List (Finset (Fin k))) (a : Finset (Fin k) → ℤ) :
    D.intersection (I::T) a = (D.chains I).level (a I) ⊓ D.intersection T a := by
  ext v
  simp only [mem_intersection,Submodule.mem_inf,List.forall_mem_cons]

noncomputable def cuts (a : Finset (Fin k) → ℤ) : List (Finset (Fin k)) → Module.End ℂ (Vec r)
  | [] => LinearMap.id
  | J::T => (cuts a T).comp (D.cut J (a J))

variable {T : List (Finset (Fin k))} {a : Finset (Fin k) → ℤ}

theorem cuts_level (h : ∀ J ∈ T, I ⊆ J) (j : ℤ) (hv : v ∈ (D.chains I).level j) :
    D.cuts a T v ∈ (D.chains I).level j := by
  induction T generalizing v with
  | nil => exact hv
  | cons J T ih =>
    obtain ⟨hJ,hT⟩ := List.forall_mem_cons.mp h
    exact ih hT (D.cut_level hJ _ _ hv)

theorem cuts_mem (h : T.Pairwise (· ⊆ ·)) (v : Vec r) : D.cuts a T v ∈ D.intersection T a := by
  induction T generalizing v with
  | nil => simp [intersection]
  | cons J T ih =>
    obtain ⟨hJ,hT⟩ := List.pairwise_cons.mp h
    rw [intersection_cons]
    exact ⟨D.cuts_level hJ _ (D.cut_mem J (a J) v),ih hT _⟩

theorem cuts_id (hv : v ∈ D.intersection T a) : D.cuts a T v = v := by
  induction T with
  | nil => rfl
  | cons J T ih =>
    rw [intersection_cons] at hv
    rw [cuts,LinearMap.comp_apply,cut_id _ _ _ hv.1,ih hv.2]

theorem cuts_killed (h : ∀ J ∈ T, I ⊆ J) (n : ℕ) (hv : ((face N I)^n).mulVec v = 0) :
    ((face N I)^n).mulVec (D.cuts a T v) = 0 := by
  induction T generalizing v with
  | nil => exact hv
  | cons J T ih =>
    obtain ⟨hJ,hT⟩ := List.forall_mem_cons.mp h
    exact ih hT ((D.morphism hJ).cut_killed _ _ hv)

theorem cuts_power (h : ∀ J ∈ T, I ⊆ J) (n : ℕ) (v : Vec r) :
    D.cuts a T (((face N I)^n).mulVec v) = ((face N I)^n).mulVec (D.cuts (fun J => a J+2*n) T v) := by
  induction T generalizing v with
  | nil => rfl
  | cons J T ih =>
    obtain ⟨hJ,hT⟩ := List.forall_mem_cons.mp h
    simp only [cuts,LinearMap.comp_apply,D.cut_power hJ,ih hT]

theorem power_mem (h : ∀ J ∈ T, I ⊆ J) (n : ℕ) (hv : v ∈ D.intersection T a) :
    ((face N I)^n).mulVec v ∈ D.intersection T (fun J => a J-2*n) := by
  rw [mem_intersection] at hv ⊢
  intro J hJ
  have hg := ((D.morphism (h J hJ)).power n).weight (a J)
  rw [D.level,show a J+(n:ℤ)*(-2) = a J-2*n by omega] at hg
  exact hg (hv J hJ)

end ZilberPink.Coordinates.JointCusp.FaceSystem
