import ZilberPink.Spectrum.Presentations.SamplePanel

/-!
# Center of a matrix operand

A single leaf uses one copy of the common product of ordinary factors.
Determinant-one actions on the output preserve its volume. If two such
operands represent points in a common component, their relative law
has mean zero. The argument does not give a bound on its second moment.
See §B5 of OpenAI, *Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation
open Filter Thermal Thermal.Matrices
open scoped Topology
noncomputable section
variable {α : Type*} {L : Ultrafilter α} {X : Type*} [Lattice X] {T : Shifted L X}
    {O x y : X}

theorem Shifted.Tails.mean (H : T.Tails O x) (J : T.Tails O y) :
    Asymptotic.const (L : Filter α) ((T.laws O).law H.point J.point).mean = T.v y - T.v x := by
  let P := (T.laws O).law H.point J.point
  have ht := P.test_reverse 0
  rw [neg_zero] at ht
  have h : P.mean = P.test false 0 - P.test true 0 := by linarith only [ht]
  rw [h,map_sub,(T.laws O).reverse,← H.call_eq J,← J.call_eq H,T.call_zero,T.call_zero,
    Shifted.gain,Shifted.gain,sup_comm y x]
  abel

namespace Reading
variable {γ : Type} [Fintype γ] (H : Reading γ) (t : γ)
local notation "a" => Formula.leaf t
local notation "U" => H.eval.matrixLog H.positive H.nonneg H.h H.D H.e H.place

private def col : Sigma (Formula.leaf t).μ ≃ Fin 1 where
  toFun _ := 0
  invFun _ := Formula.first t
  left_inv u := (Formula.eq_first t u).symm
  right_inv _ := Subsingleton.elim _ _

private def row : Empty ⊕ Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := .inr ()
  left_inv
    | .inl v => isEmptyElim v
    | .inr _ => rfl
  right_inv _ := Subsingleton.elim _ _

private def coord (d : ℕ) : Index 1 d ≃ Fin d where
  toFun := Prod.snd
  invFun i := (0,i)
  left_inv _ := Prod.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl

theorem atom_volume (ht : (H.W t).det = 1) :
    H.data.original ((a).system H.d (fun _ => 0) H.τ) =
      H.d * limUnder atTop (U (1 : Mat 1 H.d 1)) := by
  let G := (H.W t).submatrix (coord H.d) (coord H.d)
  have hg : G.det = 1 := (Matrix.det_submatrix_equiv_self _ _).trans ht
  have hi : IsUnit G.det := hg.symm ▸ isUnit_one
  have hv : G⁻¹.det = 1 := by rw [Matrix.det_nonsing_inv,hg]; simp
  have he : testMatrix H.W (a).μ (col t) ((a).jointMatrix (col t) row)
      ((fun _ => 0) ∘ (col t).symm) H.τ = G := by
    ext i j
    simp [testMatrix,scored,Rows.original,Formula.jointMatrix,Formula.scalar,col,Formula.first,G,coord]
  have hx := Formula.joint_limit H.eval H.positive H.nonneg H.pair H.h H.place H.D H.e H.W H.hW
    a (col t) row (fun _ => 0)
  rw [he] at hx
  have hn : (0 : Mat 1 H.d 1).det = 0 := Matrix.det_zero ⟨(0,⟨0,H.dim⟩)⟩
  have hy := H.eval.matrixLog_determinant H.positive H.nonneg H.pair H.h H.D H.e H.place
    G⁻¹ G (hv.trans_ne one_ne_zero)
    (fun h => by rw [h,hn] at hg; exact zero_ne_one hg) hx
  rw [Matrix.nonsing_inv_mul _ hi,hv,norm_one,Real.log_one,mul_zero,add_zero] at hy
  have hz := Formula.original_tests H.eval H.positive H.nonneg H.pair H.h H.place H.D H.e H.W H.hW
    a (col t) row (Equiv.equivOfIsEmpty Empty (Fin 0)) (fun _ => 0)
  rw [he,← hy.limUnder_eq] at hz
  simpa only [Nat.cast_one,Nat.cast_zero,one_mul,zero_mul,sub_zero] using hz

end Reading

variable {γ : Type} [Fintype γ] (P : Panel L γ)

theorem Panel.generator_mean {O : P.space} {r s : γ}
    (H : P.lattice.Tails O (P.generator r)) (J : P.lattice.Tails O (P.generator s))
    (hr : ∀ᶠ i in (L : Filter α), ((P.read i).W r).det = 1)
    (hs : ∀ᶠ i in (L : Filter α), ((P.read i).W s).det = 1) :
    ((P.lattice.laws O).law H.point J.point).mean = 0 := by
  apply Asymptotic.const_injective (L : Filter α)
  rw [map_zero,H.mean J,sub_eq_zero]
  change (P.run (Expr.leaf s)).value = (P.run (Expr.leaf r)).value
  apply (Asymptotic.mk_eq _ _ _).mpr
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hr,hs] with i hi hj
  symm
  apply sub_eq_zero.mpr
  change (P.read i).data.original ((Formula.leaf s).system _ (fun _ => P.R*0) _) / _ =
    (P.read i).data.original ((Formula.leaf r).system _ (fun _ => P.R*0) _) / _
  rw [mul_zero,(P.read i).atom_volume s hj,(P.read i).atom_volume r hi]

theorem Layout.reading_det {K : Type} [Field K] [NumberField K] [Scaling K]
    [NumberField.IsTotallyComplex K] (S : Layout K γ) {t : Scale} {B : ℝ}
    (p : Adelic.MatrixRun K t B) (n : ℝ) (z : p.experiment.Ω) (i : γ) :
    ((S.reading p n z).W i).det = 1 := by
  change (z.1.embedding.mapMatrix (S.W i)).det = 1
  rw [← RingHom.map_det,S.det,map_one]

end
end ZilberPink.Spectrum.Presentation
