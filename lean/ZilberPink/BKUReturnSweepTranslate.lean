import ZilberPink.BKUReturnSweepChart

/-! The chosen translates are equivariant regular Legendre parameters. -/

namespace ZilberPink.Coordinates.RankOneProducts.SweepChart

open Set Function AffinePrincipal CMSweep Legendre
noncomputable section
variable {B : ModelObj} {hb : B.M.StableOverAlgebraics} {Y : Subvariety B.X} {n : ℕ}
    (F : SweepChart hb n Y) (i : Fin F.piece.B.n)

theorem cut_ne : Amplify.cut (F.offset i) n ≠ 0 := by
  intro he
  have hm := F.avoids i (Classical.arbitrary _)
  exact hm (by rw [he,map_zero,map_zero])

def π (x : F.piece.B.X) : (Amplify.base (F.offset i) (F.cut_ne i)).X :=
  into _ ⟨fun _ => F.piece.B.M.chart F.j x i, F.avoids i x⟩

theorem regular : F.piece.B.M.RegularInCharts (Amplify.base (F.offset i) (F.cut_ne i)).M (F.π i) := by
  let P := rationalMap 1 (Amplify.cut (F.offset i) n)
  intro x
  refine ⟨univ,F.j,(0 : Fin 2),![1,MvPolynomial.X i],fun _ => 1,isOpen_univ,mem_univ _,fun y _ =>
    ⟨F.chart y,nonzero P _,?_⟩⟩
  have he : (model P).chart 0 (F.π i y) = Fin.cons 1 (fun _ => F.piece.B.M.chart F.j y i) := chart_into ..
  intro k
  rw [show (Amplify.base _ _).M.chart _ _ = _ from he]
  fin_cases k
  · change MvPolynomial.eval (F.piece.B.M.chart F.j y) 1 ≠ 0 ∧
      1 = MvPolynomial.eval (F.piece.B.M.chart F.j y) 1 / MvPolynomial.eval (F.piece.B.M.chart F.j y) 1
    simp
  · change MvPolynomial.eval (F.piece.B.M.chart F.j y) 1 ≠ 0 ∧ F.piece.B.M.chart F.j y i =
      MvPolynomial.eval (F.piece.B.M.chart F.j y) (MvPolynomial.X i) / MvPolynomial.eval (F.piece.B.M.chart F.j y) 1
    simp

def parameter (t : Fin n) : F.piece.B.X → Factors.line.X := Amplify.translate (F.offset i) (F.cut_ne i) t ∘ F.π i

theorem parameter_regular (t : Fin n) : F.piece.B.M.RegularInCharts Factors.line.M (F.parameter i t) :=
  (Amplify.regular _ _ t).comp (F.regular i)

theorem parameter_coord (t : Fin n) (x : F.piece.B.X) :
    AffineLine.coord (F.parameter i t x) = F.piece.B.M.chart F.j x i + Amplify.shift (F.offset i) t := by
  change (back _ (F.π i x)).val 0 + _ = _
  rw [π,back_into]

theorem coord_act (t : Fin n) (σ : ArithmeticAut) (x : F.piece.B.X) :
    AffineLine.coord (F.parameter i t (F.stable.act σ x)) = σ (AffineLine.coord (F.parameter i t x)) := by
  rw [parameter_coord,parameter_coord,(F.stable.chart_act σ (F.chart x)).2,comp_apply,map_add,map_intCast]

theorem parameter_act (t : Fin n) (σ : ArithmeticAut) (x : F.piece.B.X) :
    F.parameter i t (F.stable.act σ x) = Factors.stable_line.act σ (F.parameter i t x) := by
  apply AffineLine.coord_injective
  exact (F.coord_act i t σ x).trans (congrFun (Factors.values_axis_act σ (F.parameter i t x)) 0).symm

theorem parameter_varies (t : Fin n) {Z : Subvariety F.piece.B.X} (h : Varies (F.π i) Z) :
    Varies (F.parameter i t) Z := by
  obtain ⟨x,hx,y,hy,hn⟩ := h
  refine ⟨x,hx,y,hy,fun he => hn ?_⟩
  have hh := congrArg AffineLine.coord he
  rw [parameter_coord,parameter_coord] at hh
  exact congrArg (into _) (Subtype.ext (funext fun _ => add_right_cancel hh))

theorem exists_varies {Z : Subvariety F.piece.B.X} (h : 0 < sdim Z) : ∃ i, Varies (F.π i) Z := by
  obtain ⟨x,hx⟩ := Z.isIrreducible.1
  by_contra! hn
  have hz : Z ≤ ZilberPink.point x := by
    intro y hy
    apply F.piece.B.M.eq_of_chart_eq (F.chart y) (F.chart x)
    funext j
    have he : F.π j y = F.π j x := Classical.byContradiction fun he => hn j ⟨y,hy,x,hx,he⟩
    have hh := congrArg (fun z => (back _ z).val 0) he
    simpa only [π,back_into] using hh
  have hd := (sdim_strictMono F.piece.B.smooth.1).monotone hz
  rw [F.piece.B.point_dim] at hd
  omega

end
end ZilberPink.Coordinates.RankOneProducts.SweepChart
