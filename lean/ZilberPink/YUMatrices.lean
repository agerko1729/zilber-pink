import ZilberPink.YUGraph
import ZilberPink.YUShears

/-!
# Integral two-step unipotent periods

Integer periods act in the standard lattice. The
upper flag step is exactly the graph of the linear
functional given by the period coordinates.
-/

namespace ZilberPink.PairedFlags.Graph

open Coordinates Filter Set
open scoped Topology

variable (d : ℕ)

noncomputable def family : ShearFamily (tail d) where
  d := d
  linear := upper d
  maps := upper_maps d
  onto := upper_onto d

noncomputable def matrix (t : Vec d) : Mat (d+1) := (family d).period t

theorem matrix_mulVec (t : Vec d) (v : Vec (d+1)) :
    (matrix d t).mulVec v = Fin.cons (v 0 + dotProduct t (Fin.tail v)) (Fin.tail v) := by
  have h := (family d).period_mulVec t v
  change (matrix d t).mulVec v = v + upper d t (Fin.tail v) at h
  rw [h]
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Pi.add_apply,upper_zero,Fin.cons_zero]
  simp only [Pi.add_apply,upper_succ,add_zero,Fin.cons_succ,Fin.tail]

theorem step_graph (t : Vec d) (v : Vec (d+1)) :
    v ∈ step (grade d) (matrix d t) 0 ↔ v 0 = dotProduct t (Fin.tail v) := by
  rw [← mul_one (matrix d t),
    show step (grade d) (matrix d t * 1) 0 = (matrix d t).mulVec '' step (grade d) 1 0 from columnSpace_mul ..]
  constructor
  · rintro ⟨w,hw,rfl⟩
    rw [matrix_mulVec,Fin.cons_zero,Fin.tail_cons,(step_zero _ _).mp hw,zero_add]
  intro h
  refine ⟨Fin.cons 0 (Fin.tail v),(step_zero _ _).mpr rfl,?_⟩
  rw [matrix_mulVec,Fin.cons_zero,Fin.tail_cons,zero_add,← h,Fin.cons_self_tail]

theorem matrix_integral {t : Vec d} (h : t ∈ integerGrid d) : FixedSpan.Integral (matrix d t) := by
  have ht : ∀ i, ∃ a : ℤ, (a : ℂ) = t i := fun i => h i (mem_univ i)
  choose a ha using ht
  intro i j
  let w : Fin (d+1) → ℤ := Pi.single j 1
  have hw : (fun k => (w k : ℂ)) = (Pi.single j 1 : Vec (d+1)) := by
    funext k
    by_cases hh : k = j
    · subst k
      simp [w]
    simp [w,hh]
  have he := matrix_mulVec d t (Pi.single j 1)
  rw [Matrix.mulVec_single_one,← hw] at he
  refine ⟨Fin.cons (w 0 + dotProduct a (Fin.tail w)) (Fin.tail w) i,?_⟩
  change _ = (matrix d t).col j i
  rw [he]
  refine Fin.cases ?_ (fun k => ?_) i
  · simp only [Fin.cons_zero,Int.cast_add,dotProduct,Int.cast_sum,Int.cast_mul,ha,Fin.tail]
  rfl

theorem horizontal {k : ℕ} {g : Vec k → Vec d} (hg : AnalyticAt ℂ g 0) :
    HorizontalFrame (grade d) (matrix d ∘ g) (matrix d ∘ g) := by
  refine ⟨fun i j => ((family d).analyticAt i j _).comp hg,
    Eventually.of_forall (fun _ => ⟨(family d).period_det _,fun _ => rfl⟩),fun v j => ?_⟩
  apply (mem_step_iff _ _ (isUnit_iff_ne_zero.mpr ((family d).period_det (g 0))) _ _).mpr
  have hb (i : Fin (d+1)) : -1 ≤ grade d i ∧ grade d i ≤ 0 := by
    refine Fin.cases ?_ (fun l => ?_) i <;> simp [grade]
  intro i hi
  have h₁ := hb i
  have h₂ := hb j
  omega

end ZilberPink.PairedFlags.Graph
