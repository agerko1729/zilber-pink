import ZilberPink.AffinePrincipalDimension
import ZilberPink.SPProjection

/-!
# Concatenating the coordinates of two affine principal opens
-/

namespace ZilberPink.Coordinates.AffinePrincipal

open Function Set PrimeChart MvPolynomial
noncomputable section

variable {d t : ℕ} (p : Pol d) (q : Pol t)

def productPolynomial : Pol (d+t) := rename (Fin.castAdd t) p * rename (Fin.natAdd d) q

theorem eval_productPolynomial (x : Vec (d+t)) :
    eval x (productPolynomial p q) = eval (x ∘ Fin.castAdd t) p * eval (x ∘ Fin.natAdd d) q := by
  simp only [productPolynomial,map_mul,eval_rename]

theorem productPolynomial_ne_zero (hp : p ≠ 0) (hq : q ≠ 0) : productPolynomial p q ≠ 0 := by
  obtain ⟨x,hx⟩ := nonempty_part p hp
  obtain ⟨y,hy⟩ := nonempty_part q hq
  let v := back p ⟨x,hx⟩
  let w := back q ⟨y,hy⟩
  intro he
  have ht := eval_productPolynomial p q (Fin.append v.val w.val)
  rw [he,map_zero] at ht
  simp only [Function.comp_def,Fin.append_left,Fin.append_right] at ht
  exact mul_ne_zero v.property w.property ht.symm

def vec (x : part p) : Vec d := (back p x).val

theorem vec_injective : Injective (vec p) := fun x y h =>
  (into_back p x).symm.trans ((congrArg (into p) (Subtype.ext h)).trans (into_back p y))

def join (x : (model p).Product (model q)) : part (productPolynomial p q) :=
  into _ ⟨Fin.append (vec p x.fst) (vec q x.snd),by
    change MvPolynomial.eval _ (productPolynomial p q) ≠ 0
    rw [eval_productPolynomial]
    simp only [Function.comp_def,Fin.append_left,Fin.append_right]
    exact mul_ne_zero (back p x.fst).property (back q x.snd).property⟩

def split (x : part (productPolynomial p q)) : (model p).Product (model q) := by
  let u := vec (productPolynomial p q) x
  have h : eval u (productPolynomial p q) ≠ 0 := (back _ x).property
  rw [eval_productPolynomial,mul_ne_zero_iff] at h
  exact ⟨into p ⟨u ∘ Fin.castAdd t,h.1⟩,into q ⟨u ∘ Fin.natAdd d,h.2⟩⟩

@[simp] theorem vec_join (x : (model p).Product (model q)) :
    vec (productPolynomial p q) (join p q x) = Fin.append (vec p x.fst) (vec q x.snd) := by
  simp only [vec,join,back_into]

@[simp] theorem vec_split_left (x : part (productPolynomial p q)) :
    vec p (split p q x).fst = vec (productPolynomial p q) x ∘ Fin.castAdd t := by
  simp only [vec,split,back_into]

@[simp] theorem vec_split_right (x : part (productPolynomial p q)) :
    vec q (split p q x).snd = vec (productPolynomial p q) x ∘ Fin.natAdd d := by
  simp only [vec,split,back_into]

def productEquiv : (model p).Product (model q) ≃ part (productPolynomial p q) where
  toFun := join p q
  invFun := split p q
  left_inv _ := by
    apply ProjectiveModel.Product.ext
    · apply vec_injective p
      simp only [vec_split_left,vec_join,Function.comp_def,Fin.append_left]
    apply vec_injective q
    simp only [vec_split_right,vec_join,Function.comp_def,Fin.append_right]
  right_inv _ := by
    apply vec_injective
    rw [vec_join,vec_split_left,vec_split_right]
    funext i
    induction i using Fin.addCases <;> simp

end
end ZilberPink.Coordinates.AffinePrincipal
