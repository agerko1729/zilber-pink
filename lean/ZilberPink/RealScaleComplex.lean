import ZilberPink.RealScaleTuple

/-!
# Real representatives preserving every fixed complex polynomial relation
-/

namespace ZilberPink.Precision.RealScale

open Function Set Filter
open scoped Topology
noncomputable section

namespace Data
variable (D : Data)

open MvPolynomial
variable {m : ℕ}

def ev (x : Fin m → D.R) : MvPolynomial (Fin m) ℂ →+* D.R := eval₂Hom D.const x

theorem ev_coord (x : Fin m → D.R) (p : MvPolynomial (Fin m) ℂ) (n : ℕ) :
    D.coord n (D.ev x p) = eval (D.coord n ∘ x) p := by
  change D.coord n (eval₂ D.const x p) = _
  rw [eval₂_comp_left]
  rfl

theorem ev_reduce {x y : Fin m → D.R} (he : ∀ i, D.reduce (x i) = D.reduce (y i))
    (p : MvPolynomial (Fin m) ℂ) : D.reduce (D.ev x p) = D.reduce (D.ev y p) := by
  change D.reduce (eval₂ D.const x p) = D.reduce (eval₂ D.const y p)
  rw [eval₂_comp_left,eval₂_comp_left,show D.reduce ∘ x = D.reduce ∘ y from funext he]

private theorem split (x : Fin m → D.R) (p : MvPolynomial (Fin m) ℂ) :
    ∃ a b : MvPolynomial (Fin m) ℝ, D.ev x p = D.realEval x a + D.realEval x b * D.const Complex.I := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨C c.re,C c.im,?_⟩
    simp only [ev,realEval,eval₂Hom_C,RingHom.comp_apply,←map_mul,←map_add]
    exact congrArg D.const (Complex.re_add_im c).symm
  | add _ _ hp hq =>
    obtain ⟨a,b,hp⟩ := hp
    obtain ⟨c,e,hq⟩ := hq
    refine ⟨a+c,b+e,?_⟩
    rw [map_add,hp,hq,map_add,map_add]
    ring
  | mul_X _ i hp =>
    obtain ⟨a,b,hp⟩ := hp
    refine ⟨a*X i,b*X i,?_⟩
    rw [map_mul,hp,map_mul,map_mul]
    simp only [ev,realEval,eval₂Hom_X']
    ring

theorem complex_exact {x : Fin m → D.R} (hx : ∀ i, D.IsReal (x i)) (h : Exact (D.realEval x)) :
    Exact (D.ev x) := by
  have hr (p : MvPolynomial (Fin m) ℝ) : D.bar (D.realEval x p) = D.realEval x p :=
    RingHom.congr_fun (D.realEval_bar hx) p
  have hi : D.bar (D.const Complex.I) = -D.const Complex.I := Subtype.ext (funext fun _ => Complex.conj_I)
  filter_upwards [h] with n hn p hp
  obtain ⟨a,b,he⟩ := D.split x p
  have ht := reduce_bar (hp.trans (map_zero D.reduce).symm)
  simp only [he,map_add,map_mul,hr,hi,map_neg,map_zero] at ht
  rw [he,map_add,map_mul] at hp ⊢
  have ha : (2 : D.K) * D.reduce (D.realEval x a) = 0 := by linear_combination hp + ht
  have ha' := (mul_eq_zero.mp ha).resolve_left (by norm_num)
  rw [ha',zero_add] at hp
  have hb := (mul_eq_zero.mp hp).resolve_right ((map_ne_zero D.emb).mpr Complex.I_ne_zero)
  rw [hn a ha',hn b hb,zero_mul,add_zero]
end Data
end
end ZilberPink.Precision.RealScale
