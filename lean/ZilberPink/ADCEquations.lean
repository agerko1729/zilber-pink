import ZilberPink.ADCGraph
import ZilberPink.EquationsDescent

/-!
# Equations of a scalar graph in affine coordinates

In a standard Segre chart, the second factor has
coordinates one and the function value. Substitution
preserves the coefficient field.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set MvPolynomial Segre

variable {X K : Type} [TopologicalSpace X] [Field K] {n : ℕ} {M : ProjectiveModel X n}
  {f : X → ℂ}

def ScalarEquations (M : ProjectiveModel X n) (f : X → ℂ) (α : K →+* ℂ) : Prop :=
  ∀ j : Fin n, ∃ E : Set (Polynomial (MvPolynomial (Fin n) K)),
    ∀ x, M.rep x j ≠ 0 → ∀ w, w = f x ↔ ∀ q ∈ E, q.eval₂ (eval₂Hom α (M.chart j x)) w = 0

private theorem tensor_eval (α : K →+* ℂ) (q : MvPolynomial (Fin (n*2)) K) :
    ∃ p : Polynomial (MvPolynomial (Fin n) K), ∀ v : Vec n, ∀ w : ℂ,
      p.eval₂ (eval₂Hom α v) w = eval₂ α (tensor v ![1,w]) q := by
  induction q using MvPolynomial.induction_on with
  | C c => exact ⟨Polynomial.C (C c),by simp⟩
  | add a b ha hb =>
    obtain ⟨a',ha⟩ := ha
    obtain ⟨b',hb⟩ := hb
    exact ⟨a'+b',by simp only [Polynomial.eval₂_add,eval₂_add,ha,hb,implies_true]⟩
  | mul_X q i h =>
    obtain ⟨p,hp⟩ := h
    obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
    refine ⟨p * (Polynomial.C (MvPolynomial.X a) * ![1,Polynomial.X] b),fun v w => ?_⟩
    rw [Polynomial.eval₂_mul,hp,eval₂_mul,eval₂_X]
    change _ = _ * tensor v ![1,w] (index a b)
    rw [tensor_index]
    fin_cases b <;> simp

private theorem scalarEquations_of_cone (α : K →+* ℂ) {C : Set (Vec (n*2))}
    (hc : AlgebraicCone C) (he : M.scalarGraph f = (M.segre (AffineLine.model ∅)).rep ⁻¹' C)
    (E : Set (MvPolynomial (Fin (n*2)) K)) (hE : ∀ v, v ∈ C ↔ ∀ q ∈ E, eval₂ α v q = 0) :
    M.ScalarEquations f α := by
  choose p hp using (tensor_eval (n := n) α)
  let L := AffineLine.model ∅
  intro j
  refine ⟨p '' E,fun x hx w => ?_⟩
  let u : M.Product L := ⟨x,AffineLine.of w (by simp)⟩
  have hu : (M.segre L).rep u (index j 0) ≠ 0 := (M.segre_nonzero_iff L).mpr ⟨hx,by simp [L]⟩
  have hv : (M.segre L).chart (index j 0) u = tensor (M.chart j x) ![1,w] := by
    rw [M.segre_chart L]
    simp only [u,L,AffineLine.chart_zero,AffineLine.coord_of]
  have hh : w = f x ↔ u ∈ M.scalarGraph f := eq_comm
  rw [hh,he,mem_preimage,(M.segre L).cone_chart hu hc,hv,hE]
  constructor
  · rintro h _ ⟨q,hq,rfl⟩
    rw [hp]
    exact h q hq
  intro h q hq
  rw [← hp]
  exact h _ ⟨q,hq,rfl⟩

theorem scalarEquations_of_isClosed (hf : IsClosed (M.scalarGraph f)) :
    M.ScalarEquations f (RingHom.id ℂ) := by
  obtain ⟨C,hC,he⟩ := ((M.segre (AffineLine.model ∅)).closed_iff _).mp hf
  obtain ⟨E,hE⟩ := hC.1
  exact scalarEquations_of_cone _ hC he E (by rw [hE]; exact fun _ => Iff.rfl)

theorem scalarEquations_of_definedOverAlgebraics
    (hf : Chow.DefinedOverAlgebraics (M.segre (AffineLine.model ∅)).chow (M.scalarGraph f)) :
    M.ScalarEquations f (algebraMap (algebraicClosure ℚ ℂ) ℂ) := by
  change ∃ F : Finset (MvPolynomial (Fin (n*2)) ℂ),
    (∀ q ∈ F, (∃ d, q.IsHomogeneous d) ∧ ∀ e, IsAlgebraic ℚ (q.coeff e)) ∧
      M.scalarGraph f = {x ∈ univ | ∀ q ∈ F, eval ((M.segre (AffineLine.model ∅)).rep x) q = 0} at hf
  obtain ⟨F,hF,he⟩ := hf
  let C := {v : Vec (n*2) | ∀ q ∈ F, eval v q = 0}
  have hC : AlgebraicCone C := by
    refine ⟨⟨F,rfl⟩,fun v hv a _ q hq => ?_⟩
    obtain ⟨d,hd⟩ := (hF q hq).1
    rw [Chow.eval_smul_of_homogeneous hd,hv q hq,mul_zero]
  have he' : M.scalarGraph f = (M.segre (AffineLine.model ∅)).rep ⁻¹' C := by
    rw [he]
    ext x
    exact and_iff_right (mem_univ _)
  let α := algebraMap (algebraicClosure ℚ ℂ) ℂ
  refine scalarEquations_of_cone α hC he' {q | map α q ∈ F} fun v => ?_
  constructor
  · exact fun hv q hq => (eval_map _ _ _).symm.trans (hv _ hq)
  intro hv q hq
  obtain ⟨p,hp⟩ := Chow.exists_algebraic_lift (hF q hq).2
  have hp' : map α p ∈ F := by rwa [hp]
  rw [← hp,eval_map]
  exact hv p hp'

end ZilberPink.Coordinates.ProjectiveModel
