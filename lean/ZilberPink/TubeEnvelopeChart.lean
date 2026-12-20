import ZilberPink.TubeModelTopology

/-!
# A collision-free list of affine chart coordinates
-/

namespace ZilberPink.Coordinates.TubeModel

open Set Function RelativeLine
noncomputable section

variable {T : ModelObj} (ht : T.M.StableOverAlgebraics) {j : Fin T.n} (hj : ∀ z, T.M.rep z j ≠ 0)

def chartSite (l : Fin T.n) : Site ht where
  f t := slot (T.M.chart j t l)
  regular x := by
    refine ⟨univ,j,0,![1,MvPolynomial.X l],![1,1],isOpen_univ,mem_univ _,?_⟩
    intro t _
    refine ⟨hj t,one_ne_zero,?_⟩
    intro i
    fin_cases i <;> simp [line,slot]
  equivariant σ x := by
    apply AffineLine.coord_injective
    have he := congrFun (AffineLine.stable.chart_act σ (x:=slot (T.M.chart j x l)) (j:=0) (by simp [slot])).2 1
    rw [(ht.chart_act σ (hj x)).2]
    simpa [slot] using he.symm

variable {q : ℕ} (s : Fin q → Fin T.n) (w : ℂ)

def admissible : Set T.X :=
  {t | Injective (T.M.chart j t ∘ s) ∧ ∀ i, T.M.chart j t (s i) ≠ w}

include ht hj in
theorem admissible_open : IsOpen (admissible (j:=j) s w) := by
  let v := fun i => chartSite ht hj (s i)
  have he : admissible (j:=j) s w =
      (⋂ (i : Fin q) (l : Fin q) (_ : i ≠ l), {t | (v i).f t ≠ (v l).f t}) ∩
      (⋂ (i : Fin q), {t | (v i).f t ≠ slot w}) := by
    ext t
    simp only [admissible,mem_setOf_eq,mem_inter_iff,mem_iInter]
    constructor
    · exact fun h => ⟨fun i l hn hl => hn (h.1 (congrArg AffineLine.coord hl)),
        fun i he => h.2 i (congrArg AffineLine.coord he)⟩
    exact fun h => ⟨fun i l hl => by_contra fun hn => h.1 i l hn (congrArg slot hl),fun i he => h.2 i (congrArg slot he)⟩
  rw [he]
  refine (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite
    fun _ => ((v i).regular.isClosed_equalizer (v l).regular).isOpen_compl).inter ?_
  exact isOpen_iInter_of_finite fun i => (isClosed_singleton.preimage (v i).regular.continuous).isOpen_compl

include hj in
theorem admissible_invariant (hw : IsAlgebraic ℚ w) (σ : ArithmeticAut) :
    MapsTo (ht.act σ) (admissible (j:=j) s w) (admissible (j:=j) s w) := by
  intro t h
  change Injective (T.M.chart j (ht.act σ t) ∘ s) ∧ _
  rw [(ht.chart_act σ (hj t)).2]
  exact ⟨σ.injective.comp h.1,fun i he => h.2 i (σ.injective (he.trans (σ.fix hw).symm))⟩

end
end ZilberPink.Coordinates.TubeModel
