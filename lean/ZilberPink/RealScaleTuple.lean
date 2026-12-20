import ZilberPink.RealScaleExtension
import ZilberPink.TupleSpecialization

/-!
# Lifting real tuples to exact solutions of their fixed polynomial relations
-/

namespace ZilberPink.Precision.RealScale

open Function Set Filter
open scoped Topology
noncomputable section

namespace Data
variable (D : Data)

open MvPolynomial
variable {m : ℕ}

def realEval (x : Fin m → D.R) : MvPolynomial (Fin m) ℝ →+* D.R :=
  eval₂Hom (D.const.comp Complex.ofRealHom) x

theorem realEval_bar {x : Fin m → D.R} (hx : ∀ i, D.IsReal (x i)) :
    D.bar.comp (D.realEval x) = D.realEval x := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply,realEval,eval₂Hom_C]
    exact Subtype.ext (funext fun _ => Complex.conj_ofReal _)
  intro i
  simp only [RingHom.comp_apply,realEval,eval₂Hom_X']
  exact hx i

theorem realEval_cons (z : D.R) (x : Fin m → D.R) :
    D.realEval (Fin.cons z x) =
      (Polynomial.eval₂RingHom (D.realEval x) z).comp (finSuccEquiv ℝ m).toRingHom := by
  apply RingHom.ext
  intro f
  change _ = (finSuccEquiv ℝ m f).eval₂ (D.realEval x) z
  induction f using MvPolynomial.induction_on with
  | C a => simp [realEval,finSuccEquiv_apply]
  | add _ _ hp hq => simp only [map_add,Polynomial.eval₂_add,hp,hq]
  | mul_X _ i hp =>
    rw [map_mul,map_mul,Polynomial.eval₂_mul,hp]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [realEval,finSuccEquiv_X_zero]
    · simp [realEval,finSuccEquiv_X_succ]

theorem exists_tuple (x : Fin m → D.R) (hx : ∀ i, D.IsReal (x i)) :
    ∃ y : Fin m → D.R, (∀ i, D.IsReal (y i)) ∧ (∀ i, D.reduce (y i) = D.reduce (x i)) ∧ Exact (D.realEval y) := by
  induction m with
  | zero =>
    refine ⟨x,hx,fun _ => rfl,.of_forall fun n q hq => ?_⟩
    have he : D.reduce.comp (D.realEval x) = (D.emb.comp (D.coord n)).comp (D.realEval x) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply,realEval,eval₂Hom_C]
        rfl
      exact fun i => Fin.elim0 i
    exact (map_eq_zero D.emb).mp ((RingHom.congr_fun he q).symm.trans hq)
  | succ m ih =>
    obtain ⟨t,ht,he,h⟩ := ih (Fin.tail x) (fun i => hx i.succ)
    obtain ⟨z,hz,hv,hq⟩ := h.extend (D.realEval_bar ht) (hx 0)
    refine ⟨Fin.cons z t,?_,?_,?_⟩
    · exact Fin.cases (by simpa) (fun i => by simpa using ht i)
    · exact Fin.cases (by simpa) (fun i => by simpa only [Fin.cons_succ,Fin.tail] using he i)
    rw [realEval_cons]
    exact hq.comp _
end Data
end
end ZilberPink.Precision.RealScale
