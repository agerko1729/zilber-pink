import ZilberPink.ODMoves
import ZilberPink.OCImage

/-!
# An algebraic representative of an invariant tensor line orbit
-/

namespace ZilberPink.OrbitDescent

open Set MvPolynomial

variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (x : Copies ι α β)

noncomputable def openDet (ι : Type) [Fintype ι] [DecidableEq ι] : MvPolynomial (Option (ι × ι)) ℂ :=
  scaled (fun _ : Unit => (parameter ι).det) ()

theorem eval_openDet (u : Option (ι × ι) → ℂ) :
    eval u (openDet ι) = u none * (Matrix.of fun i j => u (some (i, j))).det := by
  rw [openDet, scaled, map_mul, eval_X, eval_rename, eval_det]
  rfl

noncomputable def lineOrbit : Set (β × (α → ι) → ℂ) :=
  values (scaled (orbitPoly x)) '' {u | eval u (openDet ι) ≠ 0}

theorem mem_lineOrbit {v : β × (α → ι) → ℂ} :
    v ∈ lineOrbit x ↔ ∃ (A : Matrix ι ι ℂ) (t : ℂ),
      A.det ≠ 0 ∧ t ≠ 0 ∧ Function.uncurry (t • act A x) = v := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    change eval u (openDet ι) ≠ 0 at hu
    rw [eval_openDet, mul_ne_zero_iff] at hu
    refine ⟨_, _, hu.2, hu.1, ?_⟩
    rw [values_scaled, values_orbitPoly]
    rfl
  rintro ⟨A, t, ha, ht, rfl⟩
  let u := fun i : Option (ι × ι) => i.elim t (fun j => A j.1 j.2)
  refine ⟨u, ?_, ?_⟩
  · change eval u (openDet ι) ≠ 0
    rw [eval_openDet]
    exact mul_ne_zero ht ha
  rw [values_scaled, values_orbitPoly]
  rfl

theorem lineOrbit_stable (h : ∀ σ : ArithmeticAut, ∃ A : Matrix ι ι ℂ, A.det ≠ 0 ∧ LineMoves x (conjugate σ x) A) :
    Stable (lineOrbit x) := by
  intro σ v hv
  obtain ⟨B, t, hb, ht, rfl⟩ := (mem_lineOrbit x).mp hv
  obtain ⟨A, ha, s, hs, he⟩ := h σ
  apply (mem_lineOrbit x).mpr
  refine ⟨B.map σ * A, σ t * s⁻¹, ?_, mul_ne_zero ((map_ne_zero σ).mpr ht) (inv_ne_zero hs), ?_⟩
  · rw [Matrix.det_mul]
    exact mul_ne_zero (map_det_ne_zero σ hb) ha
  rw [act_mul, he, map_smul, ← conjugate_act, smul_smul, mul_assoc, inv_mul_cancel₀ hs, mul_one]
  exact funext fun i => (map_mul σ t (act B x i.1 i.2)).symm

def AlgebraicLine (x : Copies ι α β) : Prop :=
  ∃ t : ℂ, t ≠ 0 ∧ ∀ i j, IsAlgebraic ℚ (t * x i j)

theorem exists_algebraicLine [Finite β]
    (h : ∀ σ : ArithmeticAut, ∃ A : Matrix ι ι ℂ, A.det ≠ 0 ∧ LineMoves x (conjugate σ x) A) :
    ∃ A : Matrix ι ι ℂ, A.det ≠ 0 ∧ AlgebraicLine (act A x) := by
  have hn : ∃ u, eval u (openDet ι) ≠ 0 := by
    let v := Function.uncurry ((1 : ℂ) • act (1 : Matrix ι ι ℂ) x)
    obtain ⟨u, hu, _⟩ := (mem_lineOrbit x (v := v)).mpr ⟨1, 1, by simp, one_ne_zero, rfl⟩
    exact ⟨u, hu⟩
  obtain ⟨u, hu, ha⟩ := stable_values_algebraic (scaled (orbitPoly x)) (openDet ι) hn (lineOrbit_stable x h)
  obtain ⟨A, t, hd, ht, he⟩ := (mem_lineOrbit x).mp ⟨u, hu, rfl⟩
  rw [← he] at ha
  exact ⟨A, hd, t, ht, fun i j => ha (i, j)⟩

end ZilberPink.OrbitDescent
