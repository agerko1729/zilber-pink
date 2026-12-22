import ZilberPink.SpinSquareLocal
import ZilberPink.SpinSquareIsometry

/-!
# Root charts and the oriented change in the ternary lattice
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

open AffineLine Filter
open scoped Topology Matrix.Norms.Frobenius
variable {P : Finset ℂ} {V : Variation (model P) 3}

structure Roots (V : Variation (model P) 3) where
  J : Space P → Square 2 ℤ
  sign : ∀ i, reversal (J i)
  g : Space P → ℂ → Vec 2
  b : Space P → Vec 3
  patch : Space P → Set (Space P)
  covers : ∀ i, i ∈ patch i
  openPatch : ∀ i x, x ∈ patch i → (model P).Near x (fun y => y ∈ patch i)
  subset : ∀ i, patch i ⊆ V.patch i
  analytic : ∀ i x, x ∈ patch i → AnalyticAt ℂ (g i) (coord x)
  upper : ∀ i x, x ∈ patch i → Upper (g i (coord x))
  root : ∀ i x, x ∈ patch i →
    sq (g i (coord x)) = (cx (act (J i)) * twist (cx (V.change i x x))).mulVec (b x)
  iso : ∀ i j x, x ∈ patch i → x ∈ patch j → Isometry (V.change i j x)

theorem Isometry.of_complex {A : Square 3 ℤ} (h : ∀ v : Vec 3, quad ((cx A).mulVec v) = quad v) :
    Isometry A := by
  intro u
  have ht := h (fun i => (u i : ℂ))
  simp only [quad,mulVec,dotProduct,Fin.sum_univ_three,cx,Matrix.map_apply,Int.coe_castRingHom] at ht ⊢
  exact_mod_cast ht

/-- Keep the location of the conic line in the Hodge filtration. -/
theorem exists_roots_high {Q : Square 3 ℚ} (hq : SplitForm Q) (hQ : ∀ i, V.Q i = Q) :
    ∃ (L : Roots V) (j : Fin 3), V.weight < 2*V.label j ∧ ∀ i,
      (model P).Near i fun x => sq (L.g i (coord x)) ∈ step V.label
        (cx (act (L.J i)) * V.H i x) (V.label j) := by
  obtain ⟨i⟩ := (inferInstance : Nonempty (Space P))
  have hf (i) : SplitForm (V.Q i) := by rw [hQ];exact hq
  obtain ⟨j,hw,hj⟩ := (hf i).high (V.polarized i i (V.covers i))
  obtain ⟨A,C,_,_,hC⟩ := V.exists_regular_realization
  change FlatForm.Adapted C (fun _ => 1) at hC
  choose J g hJ hg he using fun i => exists_root (analytic_top C j i) (conic_top C j i hC (hf i) hw hj)
  let b := fun x => top C j x (coord x)
  let G := fun i x => x ∈ V.patch i ∧ AnalyticAt ℂ (g i) (coord x) ∧ Upper (g i (coord x)) ∧
    sq (g i (coord x)) = (cx (act (J i)) * twist (cx (V.change i x x))).mulVec (b x)
  let U := fun i => {x | (model P).Near x (G i)}
  have hu (i) : i ∈ U i := by
    refine ((near_top C j i).and (near_coord ((hg i).eventually_analyticAt.and (he i)))).mono fun x h => ?_
    refine ⟨h.1.1,h.2.1,h.2.2.1,?_⟩
    rw [h.2.2.2,h.1.2,mulVec_mulVec]
  have hs (i x) (hx : x ∈ U i) : G i x := ProjectiveModel.Near.self hx
  refine ⟨⟨J,hJ,g,b,U,hu,fun i x hx => ProjectiveModel.Near.near hx,fun i x hx => (hs i x hx).1,
    fun i x hx => (hs i x hx).2.1,fun i x hx => (hs i x hx).2.2.1,fun i x hx => (hs i x hx).2.2.2,?_⟩,j,hw,?_⟩
  · intro i j x hi hj
    apply Isometry.of_complex
    intro v
    obtain ⟨c,hc,hq⟩ := hq
    have ht := V.isometry i j x (hs i x hi).1 (hs j x hj).1 v v
    simp only [hQ,hq] at ht
    exact mul_left_cancel₀ hc ht
  intro i
  refine (near_coord ((he i).and (hC.flat_steps i))).mono fun x hx => ?_
  change sq (g i (coord x)) ∈ step V.label (cx (act (J i)) * V.H i x) (V.label j)
  have hh := hx.2.2 (V.label j)
  rw [PlaneVariation.line_coord,FlatForm.flat,mul_one] at hh
  rw [hx.1.2,show step V.label _ _ = (cx (act (J i))).mulVec '' step V.label (V.H i x) (V.label j)
    from columnSpace_mul ..,←hh]
  let F := (C.C i (coord x))⁻¹
  exact ⟨_,(stepSpace V.label F (V.label j)).smul_mem F.det (column_mem_step _ _ j),rfl⟩

theorem exists_roots {Q : Square 3 ℚ} (hq : SplitForm Q) (hQ : ∀ i, V.Q i = Q) :
    Nonempty (Roots V) := by
  obtain ⟨L, _⟩ := exists_roots_high hq hQ
  exact ⟨L⟩

namespace Roots
variable (L : Roots V) {i j x : Space P}

def matrix (i j x : Space P) := act (L.J i) * twist (V.change i j x) * act (L.J j)

theorem oriented (hi : x ∈ L.patch i) (hj : x ∈ L.patch j) :
    (cx (L.matrix i j x)).mulVec (sq (L.g j (coord x))) = sq (L.g i (coord x)) := by
  rw [L.root i x hi,L.root j x hj,mulVec_mulVec,matrix,cx_mul,cx_mul,cx_twist,mul_assoc,
    ←mul_assoc (cx (act (L.J j))),(L.sign j).twice,one_mul,mul_assoc,←twist_mul,←cx_mul,
    V.cocycle i j x x (L.subset _ hi) (L.subset _ hj) (V.covers x)]

theorem lift_exists (hi : x ∈ L.patch i) (hj : x ∈ L.patch j) :
    ∃ B : Square 2 ℤ, B.det = 1 ∧ sym B = L.matrix i j x ∧
      (cx B).mulVec (L.g j (coord x)) = L.g i (coord x) := by
  obtain ⟨u,B,hu,hb,he⟩ := (L.iso _ _ _ hi hj).decompose
  let A := L.J i * B * L.J j
  have hd : A.det^2 = 1 := by simp only [A,det_mul,mul_pow,(L.sign i).det,(L.sign j).det,hb,one_mul]
  have hf : L.matrix i j x = act A := by
    unfold matrix A
    rw [he,twist_sym _ _ hu hb,act_mul,act_mul]
  rw [hf]
  exact (L.upper i x hi).lift (L.upper j x hj) hd (hf ▸ L.oriented hi hj)

end Roots
end
end ZilberPink.Fuchsian.SpinSquare
