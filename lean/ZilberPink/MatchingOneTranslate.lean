import ZilberPink.AffinePrincipalDimension

/-!
# Two dominant maps from a punctured line differing by a prescribed translation
-/

namespace ZilberPink.Coordinates.AffinePrincipal

open Function Set MvPolynomial PrimeChart
noncomputable section

variable (p : Pol 1) (hp : p ≠ 0)

def value (x : part p) : ℂ := (back p x).val 0

theorem value_injective : Injective (value p) := by
  intro x y h
  have he : back p x = back p y := Subtype.ext (funext fun j => by
    rw [Subsingleton.elim j 0]
    exact h)
  rw [← into_back p x,he,into_back]

private theorem shifted (q : Pol 1) (hq : q ≠ 0) (a : ℂ)
    (h : ∀ x ∈ region q, (fun _ => x 0 + a) ∈ region p) :
    ∃ (f : (obj q hq).X → (obj p hp).X),
      (obj q hq).M.RegularInCharts (obj p hp).M f ∧ DenseRange f ∧
      ∀ x, value p (f x) = value q x + a := by
  let A := obj q hq
  let B := obj p hp
  let g : A.X → region p := fun x => ⟨fun _ => value q x + a,h _ (back q x).property⟩
  let f : A.X → B.X := fun x => into p (g x)
  have he (x : A.X) : value p (f x) = value q x + a := by
    change (back p (into p (g x))).val 0 = _
    rw [back_into]
  have hi : Injective f := by
    intro x y hxy
    apply value_injective q
    apply add_right_cancel (b := a)
    rw [← he,← he,hxy]
  have hr : A.M.RegularInCharts B.M f := by
    change (model q).RegularInCharts (model p) f
    refine fun t => ⟨univ,0,0,![1,X 1 + C a],fun _ => 1,isOpen_univ,mem_univ _,fun u _ =>
      ⟨nonzero _ u,nonzero _ _,fun i => ?_⟩⟩
    simp only [map_one,ne_eq,one_ne_zero,not_false_eq_true,div_one,true_and]
    rw [show f u = into p (g u) from rfl,chart_into]
    fin_cases i
    · simp
    change value q u + a = eval ((model q).chart 0 u) (X 1 + C a)
    rw [map_add,eval_C,eval_X]
    rfl
  have hd : hr.imageClosure (whole A.X) = whole B.X := by
    by_contra hn
    have hh := sdim_strictMono B.smooth.1 (lt_of_le_of_ne (le_whole _) hn)
    rw [hr.sdim_imageClosure_eq_of_injOn _ hi.injOn,dimension q hq,dimension p hp] at hh
    exact lt_irrefl _ hh
  refine ⟨f,hr,?_,he⟩
  intro x
  rw [← image_univ]
  change x ∈ (hr.imageClosure (whole A.X) : Set B.X)
  rw [hd]
  exact mem_univ _

theorem exists_two_shifts (a : ℂ) :
    ∃ (q : Pol 1) (hq : q ≠ 0) (f g : (obj q hq).X → (obj p hp).X),
      (obj q hq).M.RegularInCharts (obj p hp).M f ∧ DenseRange f ∧
      (obj q hq).M.RegularInCharts (obj p hp).M g ∧ DenseRange g ∧
      ∀ x, value p (g x) - value p (f x) = a := by
  let r : Pol 1 := bind₁ (fun _ => X 0 + C a) p
  have he (x : Vec 1) : eval x r = eval (fun _ => x 0 + a) p := by
    change aeval x (bind₁ _ p) = aeval (fun _ => x 0 + a) p
    rw [aeval_bind₁]
    simp
  have hr : r ≠ 0 := by
    intro hz
    apply hp
    apply MvPolynomial.funext
    intro x
    have hx := he (fun _ => x 0 - a)
    rw [hz,map_zero,sub_add_cancel,show (fun _ => x 0) = x from funext fun i => congrArg x (Subsingleton.elim _ _)] at hx
    exact hx.symm.trans (map_zero _).symm
  let q := p * r
  have hq : q ≠ 0 := mul_ne_zero hp hr
  have hh (x : Vec 1) (hx : x ∈ region q) : eval x p ≠ 0 ∧ eval x r ≠ 0 := by
    change eval x (p * r) ≠ 0 at hx
    rwa [map_mul,mul_ne_zero_iff] at hx
  obtain ⟨f,hf,hdf,ef⟩ := shifted p hp q hq 0 fun x hx => by
    rw [add_zero,show (fun _ => x 0) = x from funext fun i => congrArg x (Subsingleton.elim _ _)]
    exact (hh x hx).1
  obtain ⟨g,hg,hdg,eg⟩ := shifted p hp q hq a fun x hx => by
    change MvPolynomial.eval (fun _ => x 0 + a) p ≠ 0
    rw [← he]
    exact (hh x hx).2
  exact ⟨q,hq,f,g,hf,hdf,hg,hdg,fun x => by rw [eg,ef,add_zero,add_sub_cancel_left]⟩

end
end ZilberPink.Coordinates.AffinePrincipal
