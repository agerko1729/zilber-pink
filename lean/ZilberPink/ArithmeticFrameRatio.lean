import ZilberPink.ArithmeticFrameFunctions
import ZilberPink.RiemannInterpolationRatio

namespace ZilberPink.ArithmeticFrame

open Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover Coordinates.ProjectiveModel MvPolynomial
variable {P : Finset ℂ} {n : ℕ} {M : Model P n} {h : M.IsArithmetic} {f : M.Ω → ℂ}

def ev (M : Model P n) (x : M.Ω) := MvPolynomial.eval₂Hom inc (M.F.pos x)

/-- A local quotient with algebraic coefficients. Its cross-multiplied
identity holds on the entire curve. -/
def Regular (M : Model P n) (f : M.Ω → ℂ) : Prop :=
  ∀ x, ∃ a b, ev M x b ≠ 0 ∧ ∀ y, ev M y a = f y * ev M y b

private def read {I : Type} (S : Finset (Fin (n+1) →₀ ℕ)) (i : S → I) (x : M.Ω) :
    (I → ℂ) →ₗ[ℂ] ℂ where
  toFun u := eval (M.F.pos x) (formOn S (u ∘ i))
  map_add' u v := by
    rw [show (u+v) ∘ i = u ∘ i + v ∘ i from rfl,map_add,map_add]
  map_smul' c u := by
    rw [show (c • u) ∘ i = c • (u ∘ i) from rfl,map_smul,smul_eval]
    rfl

private theorem read_aut {I : Type} (S : Finset (Fin (n+1) →₀ ℕ)) (i : S → I)
    (u : I → ℂ) (σ : ArithmeticAut) (x : M.Ω) :
    read S i ((h.conjugate σ).map x) (σ ∘ u) = σ (read S i x u) := by
  have he : MvPolynomial.map σ.toRingHom (formOn S (u ∘ i)) = formOn S ((σ ∘ u) ∘ i) := by
    change MvPolynomial.map σ.toRingHom (∑ e : S, monomial e.val (u (i e))) = _
    rw [map_sum]
    simp only [map_monomial]
    rfl
  change MvPolynomial.eval _ (formOn S _) = _
  rw [(h.conjugate σ).pos,← he]
  exact (MvPolynomial.map_eval σ.toRingHom _ _).symm

/-- Descend the numerator and denominator together. The nonvanishing
condition at x is imposed after finding the invariant coefficient space. -/
theorem Good.regular (hf : Good h f) : Regular M f := by
  intro x
  obtain ⟨p,q,hq,he⟩ := M.S.ratio M.F.pos_inj M.F.controlled_pos (X 0) (by simp [Sheets.CoordinatesOn.pos]) hf.controlled x
  let S := p.support
  let T := q.support
  let I := S ⊕ T
  let a (y : M.Ω) := read S (Sum.inl : S → I) y
  let b (y : M.Ω) := read T (Sum.inr : T → I) y
  let U : Submodule ℂ (I → ℂ) := {
    carrier := {u | ∀ y, a y u = f y * b y u}
    zero_mem' := by simp
    add_mem' := fun hl hr y => by rw [map_add,map_add,hl y,hr y,mul_add]
    smul_mem' := fun c u hu y => by rw [map_smul,map_smul,hu y];simp [mul_left_comm] }
  have hs (σ : ArithmeticAut) (u : I → ℂ) (hu : u ∈ U) : σ ∘ u ∈ U := by
    intro y
    let z := (h.conjugate σ).symm.map y
    rw [← (h.conjugate σ).map_symm y]
    unfold a b
    rw [read_aut (h := h),read_aut (h := h),hf.action,← map_mul]
    exact congrArg σ (hu z)
  have hU := span_algebraic_of_finite_orbit U ((finite_singleton (U : Set (I → ℂ))).subset (by
    rintro _ ⟨σ,rfl⟩
    apply Subset.antisymm
    · rintro _ ⟨u,hu,rfl⟩
      exact hs σ u hu
    exact fun u hu => ⟨σ.symm ∘ u,hs σ.symm u hu,funext fun i => σ.apply_symm_apply (u i)⟩))
  have hn : ¬ U ≤ (b x).ker := by
    intro ht
    let u : I → ℂ := Sum.elim (fun e => p.coeff e.val) (fun e => q.coeff e.val)
    have hu (y : M.Ω) : a y u = eval (M.F.pos y) p ∧ b y u = eval (M.F.pos y) q :=
      ⟨congrArg (MvPolynomial.eval (M.F.pos y)) (formOn_coeff p),congrArg (MvPolynomial.eval (M.F.pos y)) (formOn_coeff q)⟩
    have hx : u ∈ U := fun y => by rw [(hu y).1,(hu y).2,he y]
    exact hq ((hu x).2.symm.trans (ht hx))
  rw [← hU,Submodule.span_le,not_subset] at hn
  obtain ⟨u,⟨hu,hv⟩,hn⟩ := hn
  obtain ⟨r,hr⟩ := Chow.exists_algebraic_lift (algebraic_formOn (fun e : S => hv (Sum.inl e)))
  obtain ⟨t,ht⟩ := Chow.exists_algebraic_lift (algebraic_formOn (fun e : T => hv (Sum.inr e)))
  have h₁ (y : M.Ω) : ev M y r = a y u := by
    change eval₂ inc _ r = _
    rw [← eval_map,hr]
    rfl
  have h₂ (y : M.Ω) : ev M y t = b y u := by
    change eval₂ inc _ t = _
    rw [← eval_map,ht]
    rfl
  exact ⟨r,t,(h₂ x).trans_ne hn,fun y => by rw [h₁,h₂,hu y]⟩

end
end ZilberPink.ArithmeticFrame
