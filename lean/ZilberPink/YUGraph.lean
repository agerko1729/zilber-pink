import ZilberPink.YRParameter

/-!
# A two-step filtered diagram

The upper space adjoins a one-dimensional kernel to
the direct sum of two copies. The second step is
initially the graph of zero.
-/

namespace ZilberPink.PairedFlags.Graph

open Coordinates Set

variable (d : ℕ)

def tail : Vec (d+1) →ₗ[ℂ] Vec d where
  toFun := Fin.tail
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def grade : Fin (d+1) → ℤ := Fin.cons (-1) (fun _ => 0)

theorem step_zero (v : Vec (d+1)) : v ∈ step (grade d) 1 0 ↔ v 0 = 0 := by
  rw [mem_step_iff (grade d) 1 (by simp)]
  simp only [inv_one,Matrix.one_mulVec]
  refine ⟨fun h => h 0 (by simp [grade]),fun h i => ?_⟩
  refine Fin.cases (fun _ => h) (fun j hj => ?_) i
  simp [grade] at hj

theorem missing : ¬ (tail d).ker ≤ stepSpace (grade d) 1 0 := by
  intro h
  let x : Vec (d+1) := Fin.cons 1 0
  have hx : x ∈ (tail d).ker := by change Fin.tail x = 0; rw [show x = Fin.cons 1 0 from rfl,Fin.tail_cons]
  have hz := (step_zero d x).mp (h hx)
  simp [x] at hz

def rows (v : Vec d) : Matrix (Fin (d+1)) (Fin d) ℂ := Fin.cons v (fun _ => 0)

noncomputable def upper : Vec d →ₗ[ℂ] (Vec d →ₗ[ℂ] Vec (d+1)) where
  toFun v := (rows d v).mulVecLin
  map_add' v w := by
    have he : rows d (v+w) = rows d v + rows d w := by
      ext i j
      refine Fin.cases ?_ (fun k => ?_) i <;> simp [rows]
    exact LinearMap.ext fun x => by rw [he]; exact Matrix.add_mulVec (rows d v) (rows d w) x
  map_smul' c v := by
    have he : rows d (c • v) = c • rows d v := by
      ext i j
      refine Fin.cases ?_ (fun k => ?_) i <;> simp [rows]
    exact LinearMap.ext fun x => by rw [he]; exact Matrix.smul_mulVec c (rows d v) x

theorem upper_zero (v w : Vec d) : upper d v w 0 = dotProduct v w := rfl

theorem upper_succ (v w : Vec d) (i : Fin d) : upper d v w i.succ = 0 := by
  change dotProduct (rows d v i.succ) w = 0
  simp [rows]

theorem upper_maps (v : Vec d) : (upper d v).range ≤ (tail d).ker := by
  rintro _ ⟨w,rfl⟩
  exact funext fun i => upper_succ d v w i

theorem upper_onto (u : Vec d →ₗ[ℂ] Vec (d+1)) (hu : u.range ≤ (tail d).ker) :
    ∃ v, upper d v = u := by
  let T := LinearMap.toMatrix' u
  have he : rows d (T 0) = T := by
    ext i j
    refine Fin.cases rfl (fun k => ?_) i
    have h : tail d (u (Pi.single j 1)) = 0 := hu ⟨_,rfl⟩
    have hz : u (Pi.single j 1) k.succ = 0 := congrFun h k
    simp only [rows,Fin.cons_succ,Pi.zero_apply,T,LinearMap.toMatrix'_apply,hz]
  refine ⟨T 0,?_⟩
  change (rows d (T 0)).mulVecLin = u
  rw [he]
  exact Matrix.toLin'_toMatrix' u

variable (s : ℕ)

def pair : Vec (s+s) →ₗ[ℂ] Vec s × Vec s where
  toFun v := (fun i => v (Fin.castAdd s i), fun i => v (Fin.natAdd s i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def diagram : Diagram ℂ (Vec (s+s+1)) (Vec (s+s)) (Vec (s+s)) (Vec (s+s)) (Vec s) (Vec s) where
  π := tail (s+s)
  q := LinearMap.id
  j := LinearMap.id
  injective := Function.injective_id
  pair := pair s

theorem diagram_lifts (v b : Vec s) : (diagram s).Lifts (stepSpace (grade (s+s)) 1 0) v b := by
  let w := Fin.append v b
  refine ⟨Fin.cons 0 w,(step_zero _ _).mpr rfl,w,?_,?_⟩
  · change Fin.tail (Fin.cons 0 w : Vec (s+s+1)) = w
    rw [Fin.tail_cons]
  exact Prod.ext (funext (Fin.append_left v b)) (funext (Fin.append_right v b))

end ZilberPink.PairedFlags.Graph
