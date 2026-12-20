import ZilberPink.HeckeExcessSystem
import ZilberPink.CodimensionTestThreshold

/-!
# An affine model for tuples of initial conditions
-/

namespace ZilberPink.Legendre.HeckeExcess

open Set Function Filter Coordinates ModelObj DisjointCusp Factors AffineLine TriangleCusp PlaneGraph
open scoped Topology
noncomputable section
variable {k : ℕ}

abbrev Seed (k : ℕ) := Index k → ℂ

namespace Seed
variable (u : Seed k) (i : Fin k)

def x := u (i,.inl 0)
def y := u (i,.inl 1)
def A : Mat 2 := fun s t => u (i,.inr (.inl (s,t)))
def B : Mat 2 := fun s t => u (i,.inr (.inr (s,t)))

@[simp] theorem x_state (G : Family k) : x (state G 0) i = (G i).x := add_zero _
@[simp] theorem y_state (G : Family k) : y (state G 0) i = (G i).y 0 := rfl
@[simp] theorem A_state (G : Family k) : A (state G 0) i = (G i).A 0 := rfl
@[simp] theorem B_state (G : Family k) : B (state G 0) i = (G i).B 0 := rfl

abbrev size (k : ℕ) := Fintype.card (Index k)
def e (k : ℕ) := Fintype.equivFin (Index k)
def test (k : ℕ) : PrimeChart.Pol (size k) :=
  ∏ i : Fin k, MvPolynomial.X (e k (i,.inl 1)) * (1-MvPolynomial.X (e k (i,.inl 1)))

theorem valid (b : Vec (size k)) : MvPolynomial.eval b (test k) ≠ 0 ↔ ∀ i, y (b ∘ e k) i ∉ twice := by
  rw [test,map_prod,Finset.prod_ne_zero_iff]
  simp [y,twice,sub_eq_zero]
  simp only [eq_comm]

theorem test_ne (k : ℕ) : test k ≠ 0 := by
  have h := (valid (k:=k) (fun _ => 2)).mpr (by norm_num [y,twice])
  exact fun he => h (by rw [he,map_zero])

abbrev base (k : ℕ) := AffinePrincipal.obj (test k) (test_ne k)
def read (b : (base k).X) : Seed k := (AffinePrincipal.back (test k) b).val ∘ e k

def put (G : Family k) : (base k).X :=
  AffinePrincipal.into _ ⟨state G 0 ∘ (e k).symm,(valid _).mpr (fun i => by
    simpa only [y,comp_apply,Equiv.symm_apply_apply] using (G i).hy)⟩

@[simp] theorem read_put (G : Family k) : read (put G) = state G 0 := by
  funext i
  simp [read,put,comp_apply]

theorem closed (p : MvPolynomial (Index k) ℂ) :
    IsClosed {b : (base k).X | MvPolynomial.eval (read b) p = 0} := by
  simpa only [read,MvPolynomial.eval_rename] using
    (AffinePrincipal.closed_zero (test k) (test_ne k) (MvPolynomial.rename (e k) p))

theorem off (b : (base k).X) : y (read b) i ∉ twice := (valid _).mp (AffinePrincipal.back _ b).property i

def slot (i : Fin k) (b : (base k).X) : Space twice := AffineLine.of (y (read b) i) (off i b)

theorem slot_regular (i : Fin k) : (base k).M.RegularInCharts line.M (slot i) := by
  change (AffinePrincipal.model (test k)).RegularInCharts (AffineLine.model twice) (slot i)
  intro x
  refine ⟨univ,0,0,![1,MvPolynomial.X (e k (i,.inl 1)).succ],fun _ => 1,isOpen_univ,mem_univ _,
    fun z _ => ⟨AffinePrincipal.nonzero _ z,one_ne_zero,?_⟩⟩
  change ∀ m : Fin 2, _
  intro m
  change MvPolynomial.eval _ 1 ≠ 0 ∧ (AffineLine.model twice).chart 0 (slot i z) m = _
  rw [AffineLine.chart_zero]
  fin_cases m
  · simp
  · change MvPolynomial.eval ((AffinePrincipal.model (test k)).chart 0 z) 1 ≠ 0 ∧
      (AffinePrincipal.model (test k)).chart 0 z (e k (i,.inl 1)).succ =
      MvPolynomial.eval _ (MvPolynomial.X _) / MvPolynomial.eval _ 1
    simp

def out (b : (base k).X) : (power k).X := select slot id b

theorem out_regular (k : ℕ) : (base k).M.RegularInCharts (power k).M out := select_regular slot_regular id

theorem out_read (b : (base k).X) : Factors.values (origin.slot line k) (out b) = y (read b) :=
  select_values id b

end Seed
end
end ZilberPink.Legendre.HeckeExcess
