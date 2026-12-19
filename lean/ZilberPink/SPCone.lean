import Mathlib.Algebra.MvPolynomial.Monad
import ZilberPink.ConeOperations

/-!
# Equations for the Segre embedding

On a nonzero rank-one matrix the nonzero rows and columns
recover the two factors up to nonzero scalar multiples.
-/

namespace ZilberPink.Coordinates

open Set MvPolynomial

variable {n m : ℕ}

namespace AlgebraicCone

theorem inter {C D : Set (Vec n)} (hc : AlgebraicCone C) (hd : AlgebraicCone D) : AlgebraicCone (C ∩ D) := by
  obtain ⟨F, hF⟩ := hc.1
  obtain ⟨G, hG⟩ := hd.1
  refine ⟨⟨F ∪ G, ?_⟩, fun x h a ha => ⟨hc.2 _ h.1 _ ha, hd.2 _ h.2 _ ha⟩⟩
  ext v
  simp only [hF, hG, mem_inter_iff, mem_setOf_eq, mem_union, or_imp, forall_and]

theorem iInter {ι : Type*} {C : ι → Set (Vec n)} (h : ∀ i, AlgebraicCone (C i)) :
    AlgebraicCone (⋂ i, C i) := by
  choose F he using fun i => (h i).1
  refine ⟨⟨⋃ i, F i, ?_⟩, fun v hv a ha => mem_iInter.mpr fun i => (h i).2 _ (mem_iInter.mp hv i) a ha⟩
  ext v
  simp only [mem_iInter, he, mem_setOf_eq, mem_iUnion]
  exact ⟨fun h p ⟨i, hi⟩ => h i p hi, fun h i p hi => h p ⟨i, hi⟩⟩

theorem preimage_linear_formula {C : Set (Vec m)} (h : AlgebraicCone C) (f : Vec n → Vec m)
    (P : Fin m → MvPolynomial (Fin n) ℂ) (he : ∀ v i, eval v (P i) = f v i)
    (hs : ∀ (a : ℂ) v, f (a • v) = a • f v) : AlgebraicCone (f ⁻¹' C) := by
  obtain ⟨F, hF⟩ := h.1
  refine ⟨⟨bind₁ P '' F, ?_⟩, fun v hv a ha => ?_⟩
  · ext v
    have he' (p : MvPolynomial (Fin m) ℂ) : eval v (bind₁ P p) = eval (f v) p := by
      exact (eval₂Hom_bind₁ (RingHom.id ℂ) v P p).trans (congrArg (fun u => eval u p) (funext (he v)))
    simp only [hF, mem_preimage, mem_setOf_eq, forall_mem_image, he']
  · change f (a • v) ∈ C
    rw [hs]
    exact h.2 _ hv _ ha

theorem nonzero_smul_iff {C : Set (Vec n)} (h : AlgebraicCone C) (v : Vec n) {a : ℂ} (ha : a ≠ 0) :
    a • v ∈ C ↔ v ∈ C := by
  refine ⟨fun hv => ?_, fun hv => h.2 v hv a ha⟩
  simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using h.2 _ hv a⁻¹ (inv_ne_zero ha)

end AlgebraicCone

namespace Segre

def index (i : Fin n) (j : Fin m) : Fin (n*m) := finProdFinEquiv (i,j)

def tensor (x : Vec n) (y : Vec m) : Vec (n*m) :=
  fun k => x (finProdFinEquiv.symm k).1 * y (finProdFinEquiv.symm k).2

def row (i : Fin n) (v : Vec (n*m)) : Vec m := fun j => v (index i j)

def col (j : Fin m) (v : Vec (n*m)) : Vec n := fun i => v (index i j)

theorem ext {v u : Vec (n*m)} (h : ∀ (i : Fin n) (j : Fin m), v (index i j) = u (index i j)) : v = u := by
  funext k
  obtain ⟨⟨i,j⟩, rfl⟩ := finProdFinEquiv.surjective k
  exact h i j

variable (x : Vec n) (y : Vec m)

@[simp] theorem tensor_index (i : Fin n) (j : Fin m) : tensor x y (index i j) = x i * y j := by
  simp [tensor, index]

@[simp] theorem row_tensor (i : Fin n) : row i (tensor x y) = x i • y :=
  funext fun _ => tensor_index _ _ _ _

@[simp] theorem col_tensor (j : Fin m) : col j (tensor x y) = y j • x :=
  funext fun _ => (tensor_index _ _ _ _).trans (mul_comm _ _)

theorem tensor_smul (a b : ℂ) : tensor (a • x) (b • y) = (a*b) • tensor x y := by
  apply ext
  intro i j
  simp only [tensor_index, Pi.smul_apply, smul_eq_mul]
  ring

theorem exists_nonzero {x : Vec n} (hx : x ≠ 0) : ∃ i, x i ≠ 0 := by
  by_contra! h
  exact hx (funext h)

theorem tensor_ne {x : Vec n} {y : Vec m} (hx : x ≠ 0) (hy : y ≠ 0) : tensor x y ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_nonzero hx
  obtain ⟨j, hj⟩ := exists_nonzero hy
  intro h
  exact mul_ne_zero hi hj ((tensor_index _ _ _ _).symm.trans (congrFun h (index i j)))

def decomposable (n m : ℕ) : Set (Vec (n*m)) :=
  {v | ∀ (i k : Fin n) (j l : Fin m), v (index i j) * v (index k l) = v (index i l) * v (index k j)}

theorem algebraic_decomposable : AlgebraicCone (decomposable n m) := by
  let F : Fin n → Fin n → Fin m → Fin m → MvPolynomial (Fin (n*m)) ℂ := fun i k j l =>
    X (index i j) * X (index k l) - X (index i l) * X (index k j)
  refine ⟨⟨{p | ∃ i k j l, p = F i k j l}, ?_⟩, ?_⟩
  · ext v
    constructor
    · rintro h _ ⟨i,k,j,l,rfl⟩
      simpa [F, sub_eq_zero] using h i k j l
    · intro h i k j l
      simpa [F, sub_eq_zero] using h (F i k j l) ⟨i,k,j,l,rfl⟩
  · intro v h a _ i k j l
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination a^2 * h i k j l

theorem tensor_decomposable : tensor x y ∈ decomposable n m := by
  intro i k j l
  simp only [tensor_index]
  ring

theorem exists_factors {v : Vec (n*m)} (hn : v ≠ 0) (h : v ∈ decomposable n m) :
    ∃ (x : Vec n) (y : Vec m), x ≠ 0 ∧ y ≠ 0 ∧ v = tensor x y := by
  obtain ⟨k, hk⟩ := exists_nonzero hn
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
  change v (index i j) ≠ 0 at hk
  refine ⟨col j v, fun t => v (index i t) / v (index i j), fun he => hk (congrFun he i),
    fun he => div_ne_zero hk hk (congrFun he j), ext fun k l => ?_⟩
  rw [tensor_index, col, ← mul_div_assoc, eq_div_iff hk]
  exact h k i l j

def columns (m : ℕ) (C : Set (Vec n)) : Set (Vec (n*m)) := ⋂ j : Fin m, col j ⁻¹' (C ∪ {0})

def rows (n : ℕ) (D : Set (Vec m)) : Set (Vec (n*m)) := ⋂ i : Fin n, row i ⁻¹' (D ∪ {0})

theorem algebraic_columns {C : Set (Vec n)} (h : AlgebraicCone C) : AlgebraicCone (columns m C) :=
  AlgebraicCone.iInter fun j => (h.union AlgebraicCone.origin).preimage_linear_formula _
    (fun i => X (index i j)) (fun _ _ => eval_X _) (fun _ _ => rfl)

theorem algebraic_rows {D : Set (Vec m)} (h : AlgebraicCone D) : AlgebraicCone (rows n D) :=
  AlgebraicCone.iInter fun i => (h.union AlgebraicCone.origin).preimage_linear_formula _
    (fun j => X (index i j)) (fun _ _ => eval_X _) (fun _ _ => rfl)

variable {x y}

private theorem all_smul {C : Set (Vec n)} (h : AlgebraicCone C) (hx : x ≠ 0) (hy : y ≠ 0) :
    (∀ j, y j • x ∈ C ∪ {0}) ↔ x ∈ C := by
  constructor
  · intro h'
    obtain ⟨j, hj⟩ := exists_nonzero hy
    have he := (h.union AlgebraicCone.origin).nonzero_smul_iff x hj
    exact (he.mp (h' j)).resolve_right hx
  · intro h' j
    by_cases hj : y j = 0
    · right
      simp [hj]
    · exact Or.inl (h.2 x h' _ hj)

theorem mem_columns {C : Set (Vec n)} (h : AlgebraicCone C) (hx : x ≠ 0) (hy : y ≠ 0) :
    tensor x y ∈ columns m C ↔ x ∈ C := by
  simp only [columns, mem_iInter, mem_preimage, col_tensor]
  exact all_smul h hx hy

theorem mem_rows {D : Set (Vec m)} (h : AlgebraicCone D) (hx : x ≠ 0) (hy : y ≠ 0) :
    tensor x y ∈ rows n D ↔ y ∈ D := by
  simp only [rows, mem_iInter, mem_preimage, row_tensor]
  exact all_smul h hy hx

end Segre
end ZilberPink.Coordinates
